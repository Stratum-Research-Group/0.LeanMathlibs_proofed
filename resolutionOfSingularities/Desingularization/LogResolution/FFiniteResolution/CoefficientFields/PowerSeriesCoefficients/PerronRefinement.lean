import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.RefinedChartData
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialFractionClosure
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

variable {p}

namespace MonomialExponent
section
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_eq_one_of_inv_mem_adicCompletion {R : Subring Ω} (hw : ∀ y : R, w (y : Ω) ≤ 1) {e : Ω} (he : e ∈ adicCompletion w R) (he0 : e ≠ 0)
    (he' : e⁻¹ ∈ adicCompletion w R) : w e = 1 := by
  have h1 := valuation_le_one_of_mem_adicCompletion w R hw he
  have h2 := valuation_le_one_of_mem_adicCompletion w R hw he'
  rw [map_inv₀] at h2
  have hw0 : w e ≠ 0 := (map_ne_zero w).2 he0
  refine le_antisymm h1 ?_
  calc (1 : ℝ≥0) = w e * (w e)⁻¹ := (mul_inv_cancel₀ hw0).symm
    _ ≤ w e * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = w e := mul_one _

variable (w) in
noncomputable def monomialExponent (R : Subring Ω) {r : ℕ} (x : Fin r → Ω) (f : Ω) : Fin r → ℤ := by
  classical
  exact if h : IsMonomialInCompletion w R x f then Classical.choose (Classical.choose_spec h).2.2.2 else 0

theorem exists_unit_mul_prod_pow_of_isMonomialInCompletion {R : Subring Ω} {r : ℕ} {x : Fin r → Ω} {f : Ω} (h : IsMonomialInCompletion w R x f) :
    ∃ e : Ω, e ∈ adicCompletion w R ∧ e ≠ 0 ∧ e⁻¹ ∈ adicCompletion w R ∧ f = e * ∏ i, x i ^ monomialExponent w R x f i := by
  have e1 : monomialExponent w R x f = Classical.choose (Classical.choose_spec h).2.2.2 := by
    simp only [monomialExponent, dif_pos h]
  rw [e1]
  exact ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.1,
    (Classical.choose_spec h).2.2.1, Classical.choose_spec (Classical.choose_spec h).2.2.2⟩

end

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership in
theorem div_mem_monomialFractionClosure {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0} {κ : Subfield Ω} {N : ℕ}
    {τ : Fin N → Ω} (d : RegularLocalChartData p w κ τ) (A : Subring Ω) {a m : Ω}
    (ha : a ∈ monomialFractionClosure w (A : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω)))
    (hm : m ∈ monomialFractionClosure w (A : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω)))
    (hmm : IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) m) (hq : a / m ∈ adicCompletion w d.R.toSubring) :
    a / m ∈ monomialFractionClosure w (A : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) :=
  Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership.div_mem_monomialFractionClosure w d.R.toSubring (regularLocalChartData_valuation_le_one d) _ (regularLocalChartData_boundaryCoord_ne_zero d) A (regularLocalChartData_inv_mem_of_valuation_eq_one d) (regularLocalChartData_boundaryCoord_mem d) (regularLocalChartData_valuation_prod_lt_one d) ha hm hmm hq

end MonomialExponent

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
