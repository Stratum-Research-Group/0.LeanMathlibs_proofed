import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ResidueFieldMonomials
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LogarithmicDerivation

theorem isLocalOrthogonalBasis_of_isGaussOrthogonalBasis {p : ℕ} [Fact p.Prime] (hGa : IsGaussOrthogonalBasis.{u} p) : IsLocalOrthogonalBasis.{u} p := by
  intro P _ _ _ _ P₀ K' C r a j u D hsc hP0 hK hopb haff hD
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp.ne'⟩
  have hKC : K'.toSubring ≤ C := haff.2.2.1
  letI : Algebra (ball K'.toSubring ⧸ smallIdeal K'.toSubring) (ball C ⧸ smallIdeal C) :=
    (residueFieldMap K' C hKC).toAlgebra
  have hFT : Algebra.FiniteType (ball K'.toSubring ⧸ smallIdeal K'.toSubring) (ball C ⧸ smallIdeal C) :=
    finiteType K' C a haff
  have hu1 : ∀ m, ‖(u m : P)‖ ≤ 1 := (hopb.2 0 (fun _ => ⟨0, hp⟩)).2
  let γ : (ball C ⧸ smallIdeal C) →ₐ[ball K'.toSubring ⧸ smallIdeal K'.toSubring] Polynomial (ball C ⧸ smallIdeal C) :=
    { toFun := baseCoefficient hD
      map_one' := gammaZero_one hD hKC
      map_mul' := gammaZero_mul hD
      map_zero' := gammaZero_zero hD
      map_add' := gammaZero_add hD
      commutes' := fun c => by
        obtain ⟨c0, rfl⟩ := Ideal.Quotient.mk_surjective c
        rw [Polynomial.algebraMap_apply, RingHom.algebraMap_toAlgebra, map_mk]
        exact gammaZero_const hD hKC c0 }
  have hγ : ∀ g, γ g = baseCoefficient hD g := fun _ => rfl
  obtain ⟨fb, s, zb, hf0, hγf, hind, hspan⟩ := hGa _ _ j _ (span_scalars K' u hopb hu1) γ
    (fun g => by rw [hγ, coeff_gammaZero, delta_zero_eq])
    (fun g l m => by rw [hγ, hγ, coeff_gammaZero, coeff_gammaZero, coeff_gammaZero, delta_iterate])
  obtain ⟨f0, rfl⟩ := Ideal.Quotient.mk_surjective fb
  choose z0 hz0 using fun i => Ideal.Quotient.mk_surjective (zb i)
  have hf1 : ‖((f0 : C) : P)‖ = 1 :=
    le_antisymm f0.2 (not_lt.mp fun h => hf0 ((mk_eq_zero_iff _).mpr h))
  have hf : ((f0 : C) : P) ≠ 0 := by
    intro h; rw [h, norm_zero] at hf1; exact zero_ne_one hf1
  refine ⟨f0, localAlgebra C f0 hf, s, fun i => ((z0 i : C) : P), hf1, fun m hm => ?_, coe_localSubalgebra C f0 hf,
    fun i => (z0 i : C).2, ?_⟩
  · have h1 := congrArg (fun q => Polynomial.coeff q m) hγf
    simp only [hγ] at h1
    rw [coeff_gammaZero, Polynomial.coeff_C, if_neg hm.ne', delta_mk, mk_eq_zero_iff, coe_delta] at h1
    exact h1
  refine ring_localization P₀ K' C a u hsc hP0 hopb haff f0 hf1 _ (fun i => (z0 i : C).2)
    (fun i => (z0 i).2) ?_ ?_ hf
  · intro c hc hlt
    let cc : (Fin s → Fin p) → ball C := fun I => ⟨⟨c I, (hc I).1⟩, (hc I).2⟩
    have h0 := hind (fun I => Ideal.Quotient.mk (smallIdeal C) (cc I)) (by
      simp only [← hz0]
      rw [mk_sum_monomial, mk_eq_zero_iff, coe_sum_monomial]
      exact hlt)
    intro I
    have h2 := congrFun h0 I
    rw [Pi.zero_apply, mk_eq_zero_iff] at h2
    exact h2
  · intro y hyC hy1
    obtain ⟨e, cb, he⟩ := hspan (Ideal.Quotient.mk (smallIdeal C) ⟨⟨y, hyC⟩, hy1⟩)
    choose c0 hc0 using fun I => Ideal.Quotient.mk_surjective (cb I)
    refine ⟨e, fun I => ((c0 I : C) : P), fun I => ⟨(c0 I : C).2, (c0 I).2⟩, ?_⟩
    simp only [← hz0, ← hc0] at he
    rw [mk_sum_monomial, ← map_pow, ← map_mul, mk_eq_iff, coe_sum_monomial] at he
    convert he using 2

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
