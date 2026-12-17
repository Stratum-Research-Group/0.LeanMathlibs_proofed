import Desingularization.SemistableReduction.StableCharts.RegularFractions
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts
namespace ToricPointFractions
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem prod_zpow_eq_div {r : ℕ} (z : Fin r → Ω) (hz : ∀ j, z j ≠ 0) (a : Fin r → ℤ) :
    ∏ j, z j ^ a j = (∏ j, z j ^ (a j).toNat) / ∏ j, z j ^ (-a j).toNat := by
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hz j), Int.toNat_sub_toNat_neg]

variable {K : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) K)

def coordinate (j : Fin C.r) : C.R := ⟨C.x j, (C.x_mem j).1⟩

noncomputable def monomialNumerator (a : Fin C.r → ℤ) : C.R := ∏ j, coordinate C j ^ (a j).toNat

noncomputable def monomialDenominator (a : Fin C.r → ℤ) : C.R := ∏ j, coordinate C j ^ (-a j).toNat

theorem coe_monomialNumerator (a : Fin C.r → ℤ) : (monomialNumerator C a : Ω) = ∏ j, C.x j ^ (a j).toNat := by
  simp [monomialNumerator, coordinate]

theorem coe_monomialDenominator (a : Fin C.r → ℤ) : (monomialDenominator C a : Ω) = ∏ j, C.x j ^ (-a j).toNat := by
  simp [monomialDenominator, coordinate]

theorem laurentMonomial_eq_div (a : Fin C.r → ℤ) : laurentMonomial C.x a = (monomialNumerator C a : Ω) / monomialDenominator C a := by
  rw [coe_monomialNumerator, coe_monomialDenominator, laurentMonomial]
  exact prod_zpow_eq_div _ C.monomialCoordinates_ne_zero a

variable {C} {π : C.R →ₐ[k] Ω}

theorem norm_map_coordinate (hπ : IsCentredPoint C.R C.x π) (j : Fin C.r) : ‖π (coordinate C j)‖ = ‖C.x j‖ :=
  hπ.2 j (coordinate C j) rfl

theorem map_coordinate_ne_zero (hπ : IsCentredPoint C.R C.x π) (j : Fin C.r) : π (coordinate C j) ≠ 0 := by
  intro h
  have := norm_map_coordinate hπ j
  rw [h, norm_zero] at this
  exact C.monomialCoordinates_ne_zero j (norm_eq_zero.1 this.symm)

theorem map_prod_coordinate_pow (n : Fin C.r → ℕ) : π (∏ j, coordinate C j ^ n j) = ∏ j, π (coordinate C j) ^ n j := by
  rw [map_prod]
  simp only [map_pow]

theorem map_monomialDenominator_ne_zero (hπ : IsCentredPoint C.R C.x π) (a : Fin C.r → ℤ) : π (monomialDenominator C a) ≠ 0 := by
  rw [monomialDenominator, map_prod_coordinate_pow]
  exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (map_coordinate_ne_zero hπ j)

theorem evalFraction_laurentMonomial (hπ : IsCentredPoint C.R C.x π) (a : Fin C.r → ℤ) :
    IsRegularFraction π (laurentMonomial C.x a) ∧ evalFraction π (laurentMonomial C.x a) = ∏ j, π (coordinate C j) ^ a j := by
  refine ⟨⟨monomialNumerator C a, monomialDenominator C a, map_monomialDenominator_ne_zero hπ a, laurentMonomial_eq_div C a⟩, ?_⟩
  rw [evalFraction_eq_div (map_monomialDenominator_ne_zero hπ a) (laurentMonomial_eq_div C a), prod_zpow_eq_div _ (map_coordinate_ne_zero hπ) a, monomialNumerator, monomialDenominator, map_prod_coordinate_pow, map_prod_coordinate_pow]

theorem norm_evalFraction_laurentMonomial (hπ : IsCentredPoint C.R C.x π) (a : Fin C.r → ℤ) :
    ‖evalFraction π (laurentMonomial C.x a)‖ = ‖laurentMonomial C.x a‖ := by
  rw [(evalFraction_laurentMonomial hπ a).2, laurentMonomial, norm_prod, norm_prod]
  simp only [norm_zpow, norm_map_coordinate hπ]

theorem norm_evalFraction_laurentMonomial_sub_lt (hπ : IsCentredPoint C.R C.x π) (hB : ∀ j, ‖π (coordinate C j) - C.x j‖ < ‖C.x j‖)
    (a : Fin C.r → ℤ) :
    ‖evalFraction π (laurentMonomial C.x a) - laurentMonomial C.x a‖ < ‖laurentMonomial C.x a‖ := by
  have hx : ∀ j, C.x j ≠ 0 := C.monomialCoordinates_ne_zero
  set ρ : Fin C.r → Ω := fun j => π (coordinate C j) / C.x j
  have hρ : ∀ j, IsNearOne (ρ j) := fun j => by
    unfold IsNearOne
    have : ρ j - 1 = (π (coordinate C j) - C.x j) / C.x j := by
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

end ToricPointFractions
end Desingularization.SemistableReduction.FormalFlows
