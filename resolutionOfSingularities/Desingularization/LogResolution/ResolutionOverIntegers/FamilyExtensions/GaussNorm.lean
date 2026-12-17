import Mathlib

namespace Desingularization.LogResolution.ExistenceOfResolution.GaussNormRoots

open Polynomial

variable {K : Type*} [Field K] (v : AbsoluteValue K ℝ)

def InfiniteResidueField : Prop :=
  ∀ S : Finset K, ∃ u : K, v u = 1 ∧ ∀ s ∈ S, v s ≤ 1 → v (u - s) = 1

variable {v}

lemma norm_add_eq_left_of_lt (hna : IsNonarchimedean v) {a b : K} (h : v b < v a) : v (a + b) = v a := by
  apply le_antisymm
  · exact (hna a b).trans (max_le le_rfl h.le)
  · have h1 : v a ≤ max (v (a + b)) (v (-b)) := by
      have := hna (a + b) (-b)
      simpa using this
    rw [AbsoluteValue.map_neg] at h1
    rcases le_max_iff.mp h1 with h2 | h2
    · exact h2
    · exact absurd h2 (not_le.mpr h)

end Desingularization.LogResolution.ExistenceOfResolution.GaussNormRoots
