import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FractionEvaluation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
namespace ToricSubalgebra
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem prod_zpow_eq_div {r : ℕ} (z : Fin r → Ω) (hz : ∀ j, z j ≠ 0) (a : Fin r → ℤ) :
    ∏ j, z j ^ a j = (∏ j, z j ^ (a j).toNat) / ∏ j, z j ^ (-a j).toNat := by
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hz j), Int.toNat_sub_toNat_neg]

variable {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K)

def boundaryCoordInRing (j : Fin C.r) : C.R := ⟨C.x j, (C.x_mem j).1⟩

noncomputable def monomialNumerator (a : Fin C.r → ℤ) : C.R := ∏ j, boundaryCoordInRing C j ^ (a j).toNat

noncomputable def monomialDenominator (a : Fin C.r → ℤ) : C.R := ∏ j, boundaryCoordInRing C j ^ (-a j).toNat

theorem coe_monomialNumerator (a : Fin C.r → ℤ) : (monomialNumerator C a : Ω) = ∏ j, C.x j ^ (a j).toNat := by
  simp [monomialNumerator, boundaryCoordInRing]

theorem coe_monomialDenominator (a : Fin C.r → ℤ) : (monomialDenominator C a : Ω) = ∏ j, C.x j ^ (-a j).toNat := by
  simp [monomialDenominator, boundaryCoordInRing]

theorem laurentMonomial_eq_div (a : Fin C.r → ℤ) : laurentMonomial C.x a = (monomialNumerator C a : Ω) / monomialDenominator C a := by
  rw [coe_monomialNumerator, coe_monomialDenominator, laurentMonomial]
  exact prod_zpow_eq_div _ C.boundaryCoord_ne_zero a

variable {C} {π : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω}

theorem norm_apply_boundaryCoordInRing (hπ : IsCentredPoint C.R C.x π) (j : Fin C.r) : ‖π (boundaryCoordInRing C j)‖ = ‖C.x j‖ :=
  hπ.2 j (boundaryCoordInRing C j) rfl

theorem apply_boundaryCoordInRing_ne_zero (hπ : IsCentredPoint C.R C.x π) (j : Fin C.r) : π (boundaryCoordInRing C j) ≠ 0 := by
  intro h
  have := norm_apply_boundaryCoordInRing hπ j
  rw [h, norm_zero] at this
  exact C.boundaryCoord_ne_zero j (norm_eq_zero.1 this.symm)

theorem map_prod_pow_boundaryCoordInRing (n : Fin C.r → ℕ) : π (∏ j, boundaryCoordInRing C j ^ n j) = ∏ j, π (boundaryCoordInRing C j) ^ n j := by
  rw [map_prod]
  simp only [map_pow]

theorem apply_monomialDenominator_ne_zero (hπ : IsCentredPoint C.R C.x π) (a : Fin C.r → ℤ) : π (monomialDenominator C a) ≠ 0 := by
  rw [monomialDenominator, map_prod_pow_boundaryCoordInRing]
  exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (apply_boundaryCoordInRing_ne_zero hπ j)

theorem evalFraction_laurentMonomial (hπ : IsCentredPoint C.R C.x π) (a : Fin C.r → ℤ) :
    IsFractionNonvanishingAt π (laurentMonomial C.x a) ∧ evalFraction π (laurentMonomial C.x a) = ∏ j, π (boundaryCoordInRing C j) ^ a j := by
  refine ⟨⟨monomialNumerator C a, monomialDenominator C a, apply_monomialDenominator_ne_zero hπ a, laurentMonomial_eq_div C a⟩, ?_⟩
  rw [evalFraction_eq_div (apply_monomialDenominator_ne_zero hπ a) (laurentMonomial_eq_div C a), prod_zpow_eq_div _ (apply_boundaryCoordInRing_ne_zero hπ) a, monomialNumerator, monomialDenominator, map_prod_pow_boundaryCoordInRing,
    map_prod_pow_boundaryCoordInRing]

theorem norm_evalFraction_laurentMonomial (hπ : IsCentredPoint C.R C.x π) (a : Fin C.r → ℤ) :
    ‖evalFraction π (laurentMonomial C.x a)‖ = ‖laurentMonomial C.x a‖ := by
  rw [(evalFraction_laurentMonomial hπ a).2, laurentMonomial, norm_prod, norm_prod]
  simp only [norm_zpow, norm_apply_boundaryCoordInRing hπ]

theorem norm_evalFraction_laurentMonomial_sub_lt (hπ : IsCentredPoint C.R C.x π) (hB : ∀ j, ‖π (boundaryCoordInRing C j) - C.x j‖ < ‖C.x j‖)
    (a : Fin C.r → ℤ) :
    ‖evalFraction π (laurentMonomial C.x a) - laurentMonomial C.x a‖ < ‖laurentMonomial C.x a‖ := by
  have hx : ∀ j, C.x j ≠ 0 := C.boundaryCoord_ne_zero
  set ρ : Fin C.r → Ω := fun j => π (boundaryCoordInRing C j) / C.x j
  have hρ : ∀ j, IsNearOne (ρ j) := fun j => by
    unfold IsNearOne
    have : ρ j - 1 = (π (boundaryCoordInRing C j) - C.x j) / C.x j := by
      simp only [ρ]
      field_simp [hx j]
    rw [this, norm_div, div_lt_one (norm_pos_iff.2 (hx j))]
    exact hB j
  have hN : IsNearOne (∏ j, ρ j ^ a j) := IsNearOne.prod _ _ fun j _ => (hρ j).zpow (a j)
  have hm0 : laurentMonomial C.x a ≠ 0 := by
    rw [laurentMonomial]
    exact Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hx j)
  have he : evalFraction π (laurentMonomial C.x a) - laurentMonomial C.x a = (∏ j, ρ j ^ a j - 1) * laurentMonomial C.x a := by
    rw [(evalFraction_laurentMonomial hπ a).2, sub_mul, one_mul, laurentMonomial, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← mul_zpow]
    simp only [ρ]
    rw [div_mul_cancel₀ _ (hx j)]
  rw [he, norm_mul]
  exact mul_lt_of_lt_one_left (norm_pos_iff.2 hm0) hN

end ToricSubalgebra
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
