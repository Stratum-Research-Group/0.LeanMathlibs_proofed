import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialFractionClosure
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.RegularModelsInCompletion.DvdProductFactorization
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialDivisors

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (R : Subring Ω) (hw : ∀ x : R, w (x : Ω) ≤ 1)

theorem isMonomialInCompletion_of_dvd_prod_pow {r : ℕ} (x : Fin r → Ω) (hxS : ∀ i, x i ∈ adicCompletion w R)
    (hx : ∀ i, Prime (⟨x i, hxS i⟩ : completionSubring w R hw)) (δ : Ω) (hδ : δ ∈ adicCompletion w R) (n : ℕ)
    (h : (⟨δ, hδ⟩ : completionSubring w R hw) ∣ (∏ i, (⟨x i, hxS i⟩ : completionSubring w R hw)) ^ n) : IsMonomialInCompletion w R x δ := by
  obtain ⟨u, a, he⟩ := UnitMulProduct.exists_eq_unit_mul_prod_pow_of_dvd_prod_pow _ hx _ n h
  have hδe : δ = ((u : completionSubring w R hw) : Ω) * ∏ i, x i ^ ((a i : ℕ) : ℤ) := by
    have := congrArg (fun z : completionSubring w R hw => (z : Ω)) he
    simp only at this
    rw [this]; push_cast; simp [zpow_natCast]
  have hu0 : ((u : completionSubring w R hw) : Ω) ≠ 0 := by
    intro h0
    have h1 : ((u : completionSubring w R hw) : Ω) * (((u⁻¹ : (completionSubring w R hw)ˣ) : completionSubring w R hw) : Ω) = 1 := by
      rw [← Subring.coe_mul, Units.mul_inv]; rfl
    rw [h0, zero_mul] at h1; exact zero_ne_one h1
  have hinv : ((u : completionSubring w R hw) : Ω)⁻¹ = (((u⁻¹ : (completionSubring w R hw)ˣ) : completionSubring w R hw) : Ω) := by
    symm; apply eq_inv_of_mul_eq_one_left
    rw [← Subring.coe_mul, Units.inv_mul]; rfl
  refine ⟨(u : completionSubring w R hw), (u : completionSubring w R hw).2, hu0, ?_, fun i => (a i : ℤ), hδe⟩
  rw [hinv]; exact ((u⁻¹ : (completionSubring w R hw)ˣ) : completionSubring w R hw).2

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialDivisors
