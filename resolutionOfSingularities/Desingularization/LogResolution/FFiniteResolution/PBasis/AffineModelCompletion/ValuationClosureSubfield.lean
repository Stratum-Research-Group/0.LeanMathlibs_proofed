import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CompletionChartPropositions
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

universe u

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem mem_valuationClosure_of_mem {X : Set Ω} {a : Ω} (ha : a ∈ X) : a ∈ valuationClosure w X :=
  fun _ hε => ⟨a, ha, by rw [sub_self, map_zero]; exact hε⟩

theorem add_mem_valuationClosure {K : Subfield Ω} {a b : Ω} (ha : a ∈ valuationClosure w (K : Set Ω)) (hb : b ∈ valuationClosure w (K : Set Ω)) :
    a + b ∈ valuationClosure w (K : Set Ω) := by
  intro ε hε
  obtain ⟨x, hx, hax⟩ := ha ε hε
  obtain ⟨y, hy, hby⟩ := hb ε hε
  refine ⟨x + y, K.add_mem hx hy, ?_⟩
  have : a + b - (x + y) = (a - x) + (b - y) := by ring
  rw [this]; exact w.map_add_lt hax hby

theorem neg_mem_valuationClosure {K : Subfield Ω} {a : Ω} (ha : a ∈ valuationClosure w (K : Set Ω)) : -a ∈ valuationClosure w (K : Set Ω) := by
  intro ε hε
  obtain ⟨x, hx, hax⟩ := ha ε hε
  refine ⟨-x, K.neg_mem hx, ?_⟩
  have : -a - -x = -(a - x) := by ring
  rw [this, Valuation.map_neg]; exact hax

theorem mul_mem_valuationClosure {K : Subfield Ω} {a b : Ω} (ha : a ∈ valuationClosure w (K : Set Ω)) (hb : b ∈ valuationClosure w (K : Set Ω)) :
    a * b ∈ valuationClosure w (K : Set Ω) := by
  intro ε hε
  set M : ℝ≥0 := w a + w b + 1 with hM
  have hM1 : 1 ≤ M := by rw [hM]; exact le_add_self
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  set δ : ℝ≥0 := min (ε / M) 1 with hδ
  have hδ0 : 0 < δ := lt_min (div_pos hε hM0) zero_lt_one
  obtain ⟨x, hx, hax⟩ := ha δ hδ0
  obtain ⟨y, hy, hby⟩ := hb δ hδ0
  refine ⟨x * y, K.mul_mem hx hy, ?_⟩
  have e : a * b - x * y = a * (b - y) + (a - x) * y := by ring
  have hwy : w y ≤ M := by
    have : y = b - (b - y) := by ring
    rw [this]
    refine le_trans (w.map_sub _ _) (max_le ?_ ?_)
    · rw [hM]; exact le_trans le_add_self le_self_add
    · exact le_trans hby.le (le_trans (min_le_right _ _) hM1)
  have hwa : w a ≤ M := by rw [hM, add_assoc]; exact le_self_add
  have hδM : δ * M ≤ ε := by
    calc δ * M ≤ ε / M * M := mul_le_mul_of_nonneg_right (min_le_left _ _) zero_le
      _ = ε := div_mul_cancel₀ ε hM0.ne'
  rw [e]
  refine w.map_add_lt ?_ ?_
  · rw [map_mul]
    calc w a * w (b - y) ≤ M * w (b - y) := mul_le_mul_of_nonneg_right hwa zero_le
      _ < M * δ := mul_lt_mul_of_pos_left hby hM0
      _ = δ * M := mul_comm _ _
      _ ≤ ε := hδM
  · rw [map_mul]
    calc w (a - x) * w y ≤ w (a - x) * M := mul_le_mul_of_nonneg_left hwy zero_le
      _ < δ * M := mul_lt_mul_of_pos_right hax hM0
      _ ≤ ε := hδM

theorem inv_mem_valuationClosure {K : Subfield Ω} {a : Ω} (ha : a ∈ valuationClosure w (K : Set Ω)) : a⁻¹ ∈ valuationClosure w (K : Set Ω) := by
  by_cases h0 : a = 0
  · rw [h0, inv_zero]; exact mem_valuationClosure_of_mem w K.zero_mem
  intro ε hε
  have hα : 0 < w a := by
    rw [pos_iff_ne_zero]; exact (map_ne_zero w).mpr h0
  obtain ⟨x, hx, hax⟩ := ha (min (ε * w a * w a) (w a)) (lt_min (by positivity) hα)
  have hwx : w x = w a := by
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap]; exact lt_of_lt_of_le hax (min_le_right _ _)
  have hx0 : x ≠ 0 := by
    intro h; rw [h, map_zero] at hwx; exact hα.ne' hwx.symm
  refine ⟨x⁻¹, K.inv_mem hx, ?_⟩
  have e : a⁻¹ - x⁻¹ = (x - a) * a⁻¹ * x⁻¹ := by field_simp
  rw [e, map_mul, map_mul, Valuation.map_inv, Valuation.map_inv, hwx, Valuation.map_sub_swap]
  have h1 : w (a - x) * ((w a)⁻¹ * (w a)⁻¹) < ε * w a * w a * ((w a)⁻¹ * (w a)⁻¹) :=
    mul_lt_mul_of_pos_right (lt_of_lt_of_le hax (min_le_left _ _)) (by positivity)
  have h2 : ε * w a * w a * ((w a)⁻¹ * (w a)⁻¹) = ε := by field_simp
  rw [h2, ← mul_assoc] at h1
  exact h1

def closureSubfield (K : Subfield Ω) : Subfield Ω where
  carrier := valuationClosure w (K : Set Ω)
  mul_mem' := mul_mem_valuationClosure w
  one_mem' := mem_valuationClosure_of_mem w K.one_mem
  add_mem' := add_mem_valuationClosure w
  zero_mem' := mem_valuationClosure_of_mem w K.zero_mem
  neg_mem' := neg_mem_valuationClosure w
  inv_mem' := fun _ ha => inv_mem_valuationClosure w ha

theorem coe_closureSubfield (K : Subfield Ω) : (closureSubfield w K : Set Ω) = valuationClosure w (K : Set Ω) := rfl

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion
