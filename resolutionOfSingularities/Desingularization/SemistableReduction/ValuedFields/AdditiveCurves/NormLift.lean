import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.CarryMonomials
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.WittVectorRetraction
open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CoefficientBounds

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ : ℝ≥0} {A : Subalgebra k K} {W : K}

theorem seminorm_norm (h : CoefficientHypotheses v θ ρ A W) {r : ℝ≥0} (hr : r ≤ ρ) : SubringConditions (fun a : A => generator v θ r (a : K)) where
  zero := by simp only [ZeroMemClass.coe_zero]; exact norm_zero r
  add a b := by
    simp only [Subalgebra.coe_add]; rw [generatorBound_eq, generatorBound_eq, generatorBound_eq, map_add]
    exact bound_add_le ((h.conv _ a.2).monotone hr) ((h.conv _ b.2).monotone hr)
  neg a := by simp only [NegMemClass.coe_neg]; exact norm_neg r _
  mul a b := by
    simp only [Subalgebra.coe_mul]; rw [generatorBound_eq, generatorBound_eq, generatorBound_eq, map_mul]
    exact bound_mul_le ((h.conv _ a.2).monotone hr) ((h.conv _ b.2).monotone hr)
  one := by
    simp only [OneMemClass.coe_one]; rw [generatorBound_minIndex h.const hr constantCoeff_one, map_one]

open Classical in
noncomputable def lift (h : CoefficientHypotheses v θ ρ A W) (y : A ⧸ primePow h) : A :=
  if hy : y = 0 then 0 else if y = 1 then 1 else (exists_constantCoeff h y hy).choose

theorem lift_zero (h : CoefficientHypotheses v θ ρ A W) : lift h 0 = 0 := by simp [lift]

theorem one_ne_zero (h : CoefficientHypotheses v θ ρ A W) : (1 : A ⧸ primePow h) ≠ 0 := by
  intro h1
  have h2 := (mk_eq_zero h 1).1 (by rw [map_one]; exact h1)
  rw [OneMemClass.coe_one, quot_minIndex_eq h A.one_mem constantCoeff_one, map_one] at h2
  exact _root_.one_ne_zero h2

theorem lift_one (h : CoefficientHypotheses v θ ρ A W) : lift h 1 = 1 := by simp [lift, one_ne_zero h]

theorem lift_spec (h : CoefficientHypotheses v θ ρ A W) (y : A ⧸ primePow h) :
    Ideal.Quotient.mk (primePow h) (lift h y) = y ∧ (y ≠ 0 → initialIndex v θ ρ (lift h y : K)) := by
  unfold lift
  by_cases hy : y = 0
  · simp [hy]
  by_cases h1 : y = 1
  · subst h1; simp [one_ne_zero h, constantCoeff_one]
  simp only [hy, h1, dif_neg, if_false, not_false_eq_true]
  exact ⟨(exists_constantCoeff h y hy).choose_spec.2, fun _ => (exists_constantCoeff h y hy).choose_spec.1⟩

theorem valuation_lift (h : CoefficientHypotheses v θ ρ A W) (y : A ⧸ primePow h) : v (lift h y : K) = valuationH h y := by
  by_cases hy : y = 0
  · rw [hy, lift_zero, map_zero]; simp
  obtain ⟨h1, h2⟩ := lift_spec h y
  conv_rhs => rw [← h1]
  rw [valuation_mk, quot_minIndex_eq h (lift h y).2 (h2 hy)]

theorem norm_lift (h : CoefficientHypotheses v θ ρ A W) {r : ℝ≥0} (hr : r ≤ ρ) (y : A ⧸ primePow h) :
    generator v θ r (lift h y : K) = valuationH h y := by
  by_cases hy : y = 0
  · rw [hy, lift_zero, map_zero]; simpa using norm_zero r
  rw [generatorBound_minIndex h.const hr ((lift_spec h y).2 hy), valuation_lift]

theorem bound_le_norm (h : CoefficientHypotheses v θ ρ A W) {r : ℝ≥0} (hr0 : 0 < r) (hr : r ≤ ρ) (hW : v W < generator v θ r W)
    {g : K} (hg : g ∈ A) : Q v θ ρ A W g ≤ generator v θ r g := by
  rcases quot_mk h hg with h0 | ⟨γ, hγA, hγ, x, hx, rfl⟩
  · rw [h0]; exact zero_le
  rw [quot_minIndex h hγA hγ hx]
  exact coeff_valuation_lt h.const hr0 hr (fun g hg => (h.conv g hg).monotone hr) h.WA hW hγA hγ hx

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CoefficientBounds
