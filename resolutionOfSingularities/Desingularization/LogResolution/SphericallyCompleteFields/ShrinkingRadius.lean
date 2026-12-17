import Desingularization.LogResolution.SphericallyCompleteFields.MappedEquations
namespace Desingularization.LogResolution.AdditivePolynomials.ShrinkingRadius

noncomputable def shrinkingRadius (n : ℕ) : ℝ := 1 + 1 / ((n : ℝ) + 1)

theorem one_lt_shrinkingRadius (n : ℕ) : 1 < shrinkingRadius n := by
  unfold shrinkingRadius
  have : 0 < 1 / ((n : ℝ) + 1) := by positivity
  linarith

theorem shrinkingRadius_antitone : Antitone shrinkingRadius := by
  intro n n' h
  unfold shrinkingRadius
  have : 1 / ((n' : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)
  linarith

theorem exists_shrinkingRadius_mul_self_le (r : ℝ) (hr : 1 < r) : ∃ n, shrinkingRadius n * shrinkingRadius n ≤ r := by
  set δ := min 1 ((r - 1) / 3) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by linarith)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ (r - 1) / 3 := min_le_right _ _
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ0
  refine ⟨n, ?_⟩
  have h0 : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hx1 : 1 / ((n : ℝ) + 1) ≤ 1 := by linarith
  have hxx : 1 / ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) * 1 :=
    mul_le_mul_of_nonneg_left hx1 h0
  unfold shrinkingRadius
  nlinarith

theorem exists_shrinkingRadius_le (r : ℝ) (hr : 1 < r) : ∃ n, shrinkingRadius n ≤ r := by
  obtain ⟨n, hn⟩ := exists_shrinkingRadius_mul_self_le r hr
  exact ⟨n, le_trans (le_mul_of_one_le_right (by linarith [one_lt_shrinkingRadius n]) (one_lt_shrinkingRadius n).le) hn⟩

end Desingularization.LogResolution.AdditivePolynomials.ShrinkingRadius
