import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.EssFiniteTypeFractionRing
open scoped NNReal

namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.OverconvergentPolynomials

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}

def boundedSubspace (θ : K →ₐ[k] PowerSeries K) {Λ : ℝ≥0} (hG : AdmissibleData (k := k) v (evaluationMap θ) Λ) (ρ : ℝ≥0)
    (hρ : 0 < ρ) : Subalgebra k K where
  carrier := {g | ∃ C, coeffBound v ρ C (evaluationMap θ g)}
  mul_mem' := by
    rintro a b ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C * D, by rw [map_mul]; exact bound_mul hρ hC hD⟩
  add_mem' := by
    rintro a b ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨max C D, by rw [map_add]; exact bound_add (bound_mono hC (le_max_left _ _)) (bound_mono hD (le_max_right _ _))⟩
  algebraMap_mem' := by
    intro c
    refine ⟨v (algebraMap k K c), fun n => ?_⟩
    by_cases hn : n = 0
    · subst hn; simp [coeff_zero_eq (evaluationMap θ) hG]
    · rw [hG.alg c n hn]; simp

lemma exists_bound_of_bounded (θ : K →ₐ[k] PowerSeries K) {ρ C : ℝ≥0} {g : K} (h : coeffBound v ρ C (evaluationMap θ g))
    (l m : ℕ) : v (coeffMap θ m (coeffMap θ l g)) * ρ ^ (m + l) ≤ C := by
  have key := h (Finsupp.single none l + Finsupp.single (some ()) m)
  rw [coeff_phi, degree_eq_coe] at key
  simpa [add_comm] using key

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.OverconvergentPolynomials
