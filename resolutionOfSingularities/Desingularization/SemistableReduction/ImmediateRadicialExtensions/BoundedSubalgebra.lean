import Desingularization.SemistableReduction.ImmediateRadicialExtensions.FiniteAdjoinFamilyCoeff
open scoped NNReal

namespace Desingularization.SemistableReduction.AlgClosedValuedFields.OverconvergentSeries

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}

def boundedSubalgebra (θ : K →ₐ[k] PowerSeries K) {Λ : ℝ≥0} (hG : IsConvergentTaylorMap (k := k) v (compSelf θ) Λ) (ρ : ℝ≥0)
    (hρ : 0 < ρ) : Subalgebra k K where
  carrier := {g | ∃ C, WeightedCoeffsBounded v ρ C (compSelf θ g)}
  mul_mem' := by
    rintro a b ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C * D, by rw [map_mul]; exact weightedCoeffsBounded_mul hρ hC hD⟩
  add_mem' := by
    rintro a b ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨max C D, by
      rw [map_add]
      exact weightedCoeffsBounded_add (weightedCoeffsBounded_mono hC (le_max_left _ _)) (weightedCoeffsBounded_mono hD (le_max_right _ _))⟩
  algebraMap_mem' := by
    intro c
    refine ⟨v (algebraMap k K c), fun n => ?_⟩
    by_cases hn : n = 0
    · subst hn; simp [coeff_zero_map_of_isConvergentTaylorMap (compSelf θ) hG]
    · rw [hG.alg c n hn]; simp

lemma valuation_iterate_familyCoeff_le_of_weightedCoeffsBounded (θ : K →ₐ[k] PowerSeries K) {ρ C : ℝ≥0} {g : K} (h : WeightedCoeffsBounded v ρ C (compSelf θ g))
    (l m : ℕ) : v (familyCoeff θ m (familyCoeff θ l g)) * ρ ^ (m + l) ≤ C := by
  have := h (Finsupp.single none l + Finsupp.single (some ()) m)
  rw [coeff_compSelf, degree_eq_apply_none_add_apply_some] at this
  simpa [add_comm] using this

end Desingularization.SemistableReduction.AlgClosedValuedFields.OverconvergentSeries
