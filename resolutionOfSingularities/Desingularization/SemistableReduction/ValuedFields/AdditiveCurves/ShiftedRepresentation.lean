import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SeparableSpan
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.PowerSeriesBounds

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

lemma exists_constant (m : ℕ) (c : ℝ≥0) (hc : 1 < c) : ∃ c' : ℝ≥0, 1 < c' ∧ c' ^ m ≤ c := by
  by_cases hm : m = 0
  · exact ⟨2, one_lt_two, by simp [hm]; exact hc.le⟩
  · refine ⟨c ^ ((m : ℝ)⁻¹), NNReal.one_lt_rpow hc (by positivity), ?_⟩
    rw [NNReal.rpow_inv_natCast_pow c hm]

lemma adjoin_eq_adjoin_insert (E : IntermediateField k K) (α g : K) (hint : IsIntegral E α)
    (hg : g ∈ E⟮α⟯) : ∃ P : Polynomial E, aeval α P = g := by
  have h1 : g ∈ (E⟮α⟯).toSubalgebra := hg
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at h1
  obtain ⟨P, hP⟩ := h1
  exact ⟨P, hP⟩

lemma shifted_representation (E : IntermediateField k K) (α h : K) (hh : h ∈ E) (P : Polynomial E) :
    aeval (α - h) (P.comp (X + C ⟨h, hh⟩)) = aeval α P := by
  rw [aeval_comp]
  congr 1
  simp

lemma dist_add_const (v : Valuation K ℝ≥0) (E : IntermediateField k K) (x h : K) (hh : h ∈ E) :
    distanceToField v E x ≤ distanceToField v E (x - h) := by
  apply le_dist
  intro h' hh'
  rw [sub_sub]
  exact dist_le v E x _ (add_mem hh hh')

lemma dist_pos_of_derivative_ne_zero (v : Valuation K ℝ≥0) (E : IntermediateField k K) (x : K)
    (D : Derivation k K K) (C : ℝ≥0) (hC : ∀ g, v (D g) ≤ C * v g) (hE : E ≤ kernelIdeal D)
    (hx : D x = 1) : 0 < distanceToField v E x := by
  have hC0 : 0 < C := by
    by_contra h0; push Not at h0
    have := hC x; rw [hx, map_one] at this
    have : (1 : ℝ≥0) ≤ 0 := this.trans (by rw [nonpos_iff_eq_zero.mp h0, zero_mul])
    exact absurd this (by norm_num)
  refine lt_of_lt_of_le (inv_pos.mpr hC0) (le_dist v E x _ fun h hh => ?_)
  have h1 := hC (x - h)
  have hDh : D h = 0 := (mem_ker D h).mp (hE hh)
  rw [map_sub, hx, hDh, sub_zero, map_one] at h1
  rw [inv_le_iff_one_le_mul₀' hC0]
  exact h1

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.PowerSeriesBounds
