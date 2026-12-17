import Mathlib
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
theorem linearIndependent_neg_one_of_irrational {x : ℝ} (hx : Irrational x) : LinearIndependent ℚ ![(-1 : ℝ), x] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h' : -(s : ℝ) + (t : ℝ) * x = 0 := by simpa [Rat.smul_def] using h
  have ht : t = 0 := by
    by_contra ht
    have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht
    exact hx ⟨s / t, by push_cast; field_simp; linarith⟩
  refine ⟨?_, ht⟩
  rw [ht] at h'
  exact_mod_cast (by simpa using h' : (s : ℝ) = 0)
theorem irrational_or_of_irrational_sub {x y : ℝ} (h : Irrational (x - y)) : Irrational x ∨ Irrational y := by
  by_contra hn
  rw [not_or] at hn
  obtain ⟨a, rfl⟩ := not_not.1 hn.1
  obtain ⟨b, rfl⟩ := not_not.1 hn.2
  exact h ⟨a - b, by push_cast; rfl⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
