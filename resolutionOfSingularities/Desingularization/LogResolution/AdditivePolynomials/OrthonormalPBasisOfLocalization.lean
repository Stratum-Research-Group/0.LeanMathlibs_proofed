import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.AdditivePolynomials.ResidueRingExpansion
universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial

theorem hasOrthonormalPBasisOfLocalization_of_hasPBasis {p : ℕ} [Fact p.Prime] (hGa : HasPBasisAfterInvertingInvariant.{u} p) : HasOrthonormalPBasisOfLocalization.{u} p := by
  intro P _ _ _ _ P₀ K' C r a j u D hsc hP0 hK hopb haff hD
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp.ne'⟩
  have hKC : K'.toSubring ≤ C := haff.2.2.1
  letI : Algebra (unitBall K'.toSubring ⧸ openUnitBallIdeal K'.toSubring) (unitBall C ⧸ openUnitBallIdeal C) :=
    (residueMap K' C hKC).toAlgebra
  have hFT : Algebra.FiniteType (unitBall K'.toSubring ⧸ openUnitBallIdeal K'.toSubring) (unitBall C ⧸ openUnitBallIdeal C) :=
    finiteType_of_isAffinoidGenerated K' C a haff
  have hu1 : ∀ m, ‖(u m : P)‖ ≤ 1 := (hopb.2 0 (fun _ => ⟨0, hp⟩)).2
  let γ : (unitBall C ⧸ openUnitBallIdeal C) →ₐ[unitBall K'.toSubring ⧸ openUnitBallIdeal K'.toSubring] Polynomial (unitBall C ⧸ openUnitBallIdeal C) :=
    { toFun := residueActionPolynomial hD
      map_one' := residueActionPolynomial_one hD hKC
      map_mul' := residueActionPolynomial_mul hD
      map_zero' := residueActionPolynomial_zero hD
      map_add' := residueActionPolynomial_add hD
      commutes' := fun c => by
        obtain ⟨c0, rfl⟩ := Ideal.Quotient.mk_surjective c
        rw [Polynomial.algebraMap_apply, RingHom.algebraMap_toAlgebra, residueMap_mk]
        exact residueActionPolynomial_ballInclusion hD hKC c0 }
  have hγ : ∀ g, γ g = residueActionPolynomial hD g := fun _ => rfl
  obtain ⟨fb, s, zb, hf0, hγf, hind, hspan⟩ := hGa _ _ j _ (exists_eq_sum_evalMonomial_mul_pow K' u hopb hu1) γ
    (fun g => by rw [hγ, coeff_residueActionPolynomial, residueActionCoeff_zero])
    (fun g l m => by rw [hγ, hγ, coeff_residueActionPolynomial, coeff_residueActionPolynomial, coeff_residueActionPolynomial, residueActionCoeff_residueActionCoeff])
  obtain ⟨f0, rfl⟩ := Ideal.Quotient.mk_surjective fb
  choose z0 hz0 using fun i => Ideal.Quotient.mk_surjective (zb i)
  have hf1 : ‖((f0 : C) : P)‖ = 1 :=
    le_antisymm f0.2 (not_lt.mp fun h => hf0 ((mk_eq_zero_iff_norm_lt_one _).mpr h))
  have hf : ((f0 : C) : P) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hf1
    exact zero_ne_one hf1
  refine ⟨f0, closureLocalization C f0 hf, s, fun i => ((z0 i : C) : P), hf1, fun m hm => ?_, coe_closureLocalization C f0 hf,
    fun i => (z0 i : C).2, ?_⟩
  · have h1 := congrArg (fun q => Polynomial.coeff q m) hγf
    simp only [hγ] at h1
    rw [coeff_residueActionPolynomial, Polynomial.coeff_C, if_neg hm.ne', residueActionCoeff_mk, mk_eq_zero_iff_norm_lt_one, coe_actionCoeffOnBall] at h1
    exact h1
  refine isOrthonormalPBasisOfRing_closureLocalization P₀ K' C a u hsc hP0 hopb haff f0 hf1 _ (fun i => (z0 i : C).2)
    (fun i => (z0 i).2) ?_ ?_ hf
  · intro c hc hlt
    let cc : (Fin s → Fin p) → unitBall C := fun I => ⟨⟨c I, (hc I).1⟩, (hc I).2⟩
    have h0 := hind (fun I => Ideal.Quotient.mk (openUnitBallIdeal C) (cc I)) (by
      simp only [← hz0]
      rw [mk_sum_evalMonomial_mul_pow, mk_eq_zero_iff_norm_lt_one, coe_sum_evalMonomial_mul_pow]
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
    rw [mk_sum_evalMonomial_mul_pow, ← map_pow, ← map_mul, mk_eq_mk_iff_norm_sub_lt_one, coe_sum_evalMonomial_mul_pow] at he
    convert he using 2

end Desingularization.LogResolution.AnalyticFrames
