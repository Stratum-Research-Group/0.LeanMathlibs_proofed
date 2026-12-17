import Mathlib
universe u

namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ElementaryMatrixFiltration

lemma choose_mul_self_dvd (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) : p ∣ (p * n).choose n := by
  have hp : p.Prime := Fact.out
  have hp0 : 0 < p := hp.pos
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hL := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p * n) (k := n) (p := p)
    rw [Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp0] at hL
    rw [← Nat.modEq_zero_iff_dvd]
    refine hL.trans ?_
    by_cases hm : n % p = 0
    · obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hm
      rw [hm, Nat.mul_div_cancel_left _ hp0, Nat.choose_zero_right, one_mul,
        Nat.modEq_zero_iff_dvd]
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp at hn
        · exact h
      have hlt : m < p * m := by
        have : 2 ≤ p := hp.two_le
        nlinarith
      exact ih m hlt hm1
    · rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hm), zero_mul]

lemma choose_mul_pow_modEq (p : ℕ) [Fact p.Prime] (v a b : ℕ) :
    (p ^ v * a).choose (p ^ v * b) ≡ a.choose b [MOD p] := by
  induction v with
  | zero => simp [Nat.ModEq.refl]
  | succ v ih =>
    rw [pow_succ', mul_assoc, mul_assoc]
    exact (Choose.choose_mul_mul_modEq_choose_nat).trans ih

lemma exists_choose_not_dvd (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) (h : ∀ e : ℕ, n ≠ p ^ e) :
    ∃ i, 0 < i ∧ i < n ∧ ¬ p ∣ n.choose i := by
  have hp : p.Prime := Fact.out
  obtain ⟨v, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) p hp.one_lt.ne'
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hu1 : u ≠ 1 := by rintro rfl; exact h v (by simp)
  have hpv : 0 < p ^ v := pow_pos hp.pos v
  refine ⟨p ^ v, hpv, ?_, ?_⟩
  · have : 2 ≤ u := by omega
    nlinarith
  · intro hd
    have hM := choose_mul_pow_modEq p v u 1
    rw [mul_one, Nat.choose_one_right] at hM
    apply hu
    rw [← Nat.modEq_zero_iff_dvd] at hd ⊢
    exact hM.symm.trans hd

lemma iterate_comm {κ : Type u} [Field κ] {M : ℕ} (ψ : ℕ → Matrix (Fin M) (Fin M) κ)
    (hit : ∀ i j : ℕ, ψ i * ψ j = ((i + j).choose i : κ) • ψ (i + j)) (i j : ℕ) :
    ψ i * ψ j = ψ j * ψ i := by
  rw [hit, hit, add_comm j i, Nat.choose_symm_add]

lemma iterate_pow_eq_zero (p : ℕ) [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {M : ℕ}
    (ψ : ℕ → Matrix (Fin M) (Fin M) κ)
    (hit : ∀ i j : ℕ, ψ i * ψ j = ((i + j).choose i : κ) • ψ (i + j)) (n : ℕ) (hn : 1 ≤ n) :
    ψ n ^ p = 0 := by
  have hp : p.Prime := Fact.out
  have key : ∀ k : ℕ, ∃ a : κ, ψ n ^ (k + 1) = a • ψ ((k + 1) * n) := by
    intro k
    induction k with
    | zero => exact ⟨1, by simp⟩
    | succ k ih =>
      obtain ⟨a, ha⟩ := ih
      refine ⟨a * (((k + 1) * n + n).choose ((k + 1) * n) : κ), ?_⟩
      rw [pow_succ, ha, smul_mul_assoc, hit, smul_smul]
      congr 2
      ring
  have h2 := hp.two_le
  obtain ⟨a, ha⟩ := key (p - 2)
  have e1 : p - 2 + 1 = p - 1 := by omega
  have e2 : p = p - 1 + 1 := by omega
  rw [e1] at ha
  rw [e2, pow_succ, ha, smul_mul_assoc, hit, Nat.choose_symm_add]
  have e3 : (p - 1) * n + n = p * n := by
    conv_rhs => rw [e2]
    ring
  rw [e3]
  have hz : (((p * n).choose n : ℕ) : κ) = 0 :=
    (CharP.cast_eq_zero_iff κ p _).mpr (choose_mul_self_dvd p n hn)
  rw [hz, zero_smul, smul_zero]

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ElementaryMatrixFiltration
