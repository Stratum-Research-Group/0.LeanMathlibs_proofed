import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelSubgroups.ResidueFieldPBasis
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AnalyticFrames.ResidueAction

theorem existsOrthonormalPBasisOfLocalization_of_gaAction {p : ℕ} [Fact p.Prime] (hGa : ExistsPBasisLocalizationOfGaAction.{u} p) : ExistsOrthonormalPBasisOfLocalization.{u} p := by
  intro P _ _ _ _ P₀ K' C r a j u D hsc hP0 hK hopb haff hD
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp.ne'⟩
  have hKC : K'.toSubring ≤ C := haff.2.2.1
  letI : Algebra (unitBall K'.toSubring ⧸ openUnitBallIdeal K'.toSubring) (unitBall C ⧸ openUnitBallIdeal C) :=
    (residueRingMap K' C hKC).toAlgebra
  have hFT : Algebra.FiniteType (unitBall K'.toSubring ⧸ openUnitBallIdeal K'.toSubring) (unitBall C ⧸ openUnitBallIdeal C) :=
    finiteType_residueRing K' C a haff
  have hu1 : ∀ m, ‖(u m : P)‖ ≤ 1 := (hopb.2 0 (fun _ => ⟨0, hp⟩)).2
  let γ : (unitBall C ⧸ openUnitBallIdeal C) →ₐ[unitBall K'.toSubring ⧸ openUnitBallIdeal K'.toSubring] Polynomial (unitBall C ⧸ openUnitBallIdeal C) :=
    { toFun := residueAction hD
      map_one' := residueAction_one hD hKC
      map_mul' := residueAction_mul hD
      map_zero' := residueAction_zero hD
      map_add' := residueAction_add hD
      commutes' := fun c => by
        obtain ⟨c0, rfl⟩ := Ideal.Quotient.mk_surjective c
        rw [Polynomial.algebraMap_apply, RingHom.algebraMap_toAlgebra, residueRingMap_mk]
        exact residueAction_mk_unitBallInclusion hD hKC c0 }
  have hγ : ∀ g, γ g = residueAction hD g := fun _ => rfl
  obtain ⟨fb, s, zb, hf0, hγf, hind, hspan⟩ := hGa _ _ j _ (exists_residueField_eq_sum_basisMonomial_mul_pow K' u hopb hu1) γ
    (fun g => by rw [hγ, coeff_residueAction, residueActionCoeff_zero])
    (fun g l m => by rw [hγ, hγ, coeff_residueAction, coeff_residueAction, coeff_residueAction, residueActionCoeff_residueActionCoeff])
  obtain ⟨f0, rfl⟩ := Ideal.Quotient.mk_surjective fb
  choose z0 hz0 using fun i => Ideal.Quotient.mk_surjective (zb i)
  have hf1 : ‖((f0 : C) : P)‖ = 1 :=
    le_antisymm f0.2 (not_lt.mp fun h => hf0 ((mk_eq_zero_iff_norm_lt_one _).mpr h))
  have hf : ((f0 : C) : P) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hf1
    exact zero_ne_one hf1
  refine ⟨f0, closureAway C f0 hf, s, fun i => ((z0 i : C) : P), hf1, fun m hm => ?_, coe_closureAway C f0 hf,
    fun i => (z0 i : C).2, ?_⟩
  · have h1 := congrArg (fun q => Polynomial.coeff q m) hγf
    simp only [hγ] at h1
    rw [coeff_residueAction, Polynomial.coeff_C, if_neg hm.ne', residueActionCoeff_mk, mk_eq_zero_iff_norm_lt_one, coe_actionCoeffUnitBall] at h1
    exact h1
  refine isOrthonormalPBasis_closureAway P₀ K' C a u hsc hP0 hopb haff f0 hf1 _ (fun i => (z0 i : C).2)
    (fun i => (z0 i).2) ?_ ?_ hf
  · intro c hc hlt
    let cc : (Fin s → Fin p) → unitBall C := fun I => ⟨⟨c I, (hc I).1⟩, (hc I).2⟩
    have h0 := hind (fun I => Ideal.Quotient.mk (openUnitBallIdeal C) (cc I)) (by
      simp only [← hz0]
      rw [sum_prod_mk_pow_mul_pow_eq_mk, mk_eq_zero_iff_norm_lt_one, coe_sum_prod_pow_mul_pow]
      exact hlt)
    intro I
    have h2 := congrFun h0 I
    rw [Pi.zero_apply, mk_eq_zero_iff_norm_lt_one] at h2
    exact h2
  · intro y hyC hy1
    obtain ⟨e, cb, he⟩ := hspan (Ideal.Quotient.mk (openUnitBallIdeal C) ⟨⟨y, hyC⟩, hy1⟩)
    choose c0 hc0 using fun I => Ideal.Quotient.mk_surjective (cb I)
    refine ⟨e, fun I => ((c0 I : C) : P), fun I => ⟨(c0 I : C).2, (c0 I).2⟩, ?_⟩
    simp only [← hz0, ← hc0] at he
    rw [sum_prod_mk_pow_mul_pow_eq_mk, ← map_pow, ← map_mul, mk_eq_mk_iff_norm_sub_lt_one, coe_sum_prod_pow_mul_pow] at he
    convert he using 2

end Desingularization.SemistableReduction.AnalyticFrames
