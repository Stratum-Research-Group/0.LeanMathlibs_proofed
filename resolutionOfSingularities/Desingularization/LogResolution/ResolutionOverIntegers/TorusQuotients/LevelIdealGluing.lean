import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LevelIdeal

theorem exists_nat_between_mul (D : ℕ) (hD : 1 ≤ D) {x y : ℝ} (hxy : x < y) : ∃ N U U' : ℕ, 1 ≤ N ∧ 1 ≤ U ∧ 1 ≤ U' ∧
    (N : ℝ) * D * x + 1 ≤ (U' : ℝ) - U ∧ (U' : ℝ) - U ≤ (N : ℝ) * D * y - 1 := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨n, hn⟩ := exists_nat_gt (3 / (D * (y - x)))
  have hyx : 0 < y - x := sub_pos.2 hxy
  have hN : (3 : ℝ) < ((n + 1 : ℕ) : ℝ) * D * (y - x) := by
    rw [div_lt_iff₀ (mul_pos hD' hyx)] at hn
    push_cast; nlinarith [mul_pos hD' hyx]
  set N := n + 1
  set m : ℤ := ⌈(N : ℝ) * D * x + 1⌉
  have m1 : (N : ℝ) * D * x + 1 ≤ m := Int.le_ceil _
  have m2 : (m : ℝ) < (N : ℝ) * D * x + 1 + 1 := Int.ceil_lt_add_one _
  have e : (((m.toNat + 1 : ℕ) : ℝ) - ((-m).toNat + 1 : ℕ)) = (m : ℝ) := by
    have := Int.toNat_sub_toNat_neg m
    push_cast
    have : ((m.toNat : ℤ) : ℝ) - (((-m).toNat : ℤ) : ℝ) = (m : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  refine ⟨N, (-m).toNat + 1, m.toNat + 1, by omega, by omega, by omega, ?_, ?_⟩
  · rw [e]; exact m1
  · rw [e]; nlinarith

theorem le_exp_neg_one_mul_of_log_le {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (e : Real.log u ≤ Real.log v - 1) :
    u ≤ Real.exp (-1) * v := by
  rw [← Real.exp_log hu, ← Real.exp_log hv, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LevelIdeal
