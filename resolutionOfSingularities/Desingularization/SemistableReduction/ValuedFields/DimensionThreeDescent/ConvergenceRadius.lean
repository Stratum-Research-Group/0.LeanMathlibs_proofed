import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.Wound
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.OrthonormalBasisLattice

noncomputable def radical (n : ℕ) : ℝ := 1 + 1 / ((n : ℝ) + 1)

theorem one_lt_radius (n : ℕ) : 1 < radical n := by
  unfold radical
  have : 0 < 1 / ((n : ℝ) + 1) := by positivity
  linarith

theorem radius_antitone : Antitone radical := by
  intro n n' h
  unfold radical
  have : 1 / ((n' : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)
  linarith

theorem radius_lt_of_norm_lt (r : ℝ) (hr : 1 < r) : ∃ n, radical n * radical n ≤ r := by
  set δ := min 1 ((r - 1) / 3) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by linarith)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ (r - 1) / 3 := min_le_right _ _
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ0
  refine ⟨n, ?_⟩
  have h0 : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  unfold radical
  nlinarith

theorem radius_le (r : ℝ) (hr : 1 < r) : ∃ n, radical n ≤ r := by
  obtain ⟨n, hn⟩ := radius_lt_of_norm_lt r hr
  exact ⟨n, le_trans (le_mul_of_one_le_right (by linarith [one_lt_radius n]) (one_lt_radius n).le) hn⟩

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.OrthonormalBasisLattice
