import Desingularization.SemistableReduction.LevelSubgroups.FiniteSubgroupInvariantFactor
universe u

namespace Desingularization.SemistableReduction.AnalyticFrames.AdditiveSeries

noncomputable section
open PowerSeries Module Submodule

section
variable {E : Type u} [Field E] (p : ℕ) [Fact p.Prime] [CharP E p]

theorem charP_powerSeries : CharP E⟦X⟧ p :=
  charP_of_injective_algebraMap (R := E) (A := E⟦X⟧) (fun a b h => by
    rw [PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply] at h
    simpa using C_injective h) p

attribute [local instance] charP_powerSeries

theorem coeff_pow_prime_pow (f : E⟦X⟧) (n k : ℕ) :
    coeff k (f ^ p ^ n) = if p ^ n ∣ k then coeff (k / p ^ n) f ^ p ^ n else 0 := by
  have hpn : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  rw [← coeff_coe_trunc_of_lt (Nat.lt_succ_self k), ← trunc_trunc_pow, coeff_coe_trunc_of_lt (Nat.lt_succ_self k),
    ← Polynomial.coe_pow, Polynomial.coeff_coe, ← Polynomial.map_iterateFrobenius_expand, Polynomial.coeff_map,
    Polynomial.coeff_expand hpn]
  split_ifs with h
  · rw [iterateFrobenius_def, coeff_trunc, if_pos]
    calc k / p ^ n ≤ k := Nat.div_le_self _ _
      _ < k + 1 := Nat.lt_succ_self k
  · simp

def subalgebraSeriesInXPow (M : ℕ) : Subalgebra E E⟦X⟧ where
  carrier := {x | ∀ k, coeff k x ≠ 0 → p ^ M ∣ k}
  mul_mem' {x y} hx hy k hk := by
    rw [coeff_mul] at hk
    obtain ⟨⟨i, j⟩, hij, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [← hij]
    exact dvd_add (hx i (left_ne_zero_of_mul hne)) (hy j (right_ne_zero_of_mul hne))
  add_mem' {x y} hx hy k hk := by
    rw [map_add] at hk
    by_cases h : coeff k x = 0
    · rw [h, zero_add] at hk; exact hy k hk
    · exact hx k h
  algebraMap_mem' c k hk := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, coeff_one] at hk
    split_ifs at hk with h
    · rw [h]; exact dvd_zero _
    · simp at hk

theorem pow_prime_pow_mem_subalgebraSeriesInXPow (f : E⟦X⟧) (M : ℕ) : f ^ p ^ M ∈ subalgebraSeriesInXPow (E := E) p M := by
  intro k hk
  rw [coeff_pow_prime_pow] at hk
  split_ifs at hk with h
  · exact h
  · exact absurd rfl hk

def IsAdditiveSeries (f : E⟦X⟧) : Prop := ∀ n, coeff n f ≠ 0 → ∃ e, n = p ^ e

theorem isAdditiveSeries_pow_pow {f : E⟦X⟧} (hf : IsAdditiveSeries p f) (n : ℕ) : IsAdditiveSeries p (f ^ p ^ n) := by
  intro k hk
  rw [coeff_pow_prime_pow] at hk
  split_ifs at hk with h
  · obtain ⟨e, he⟩ := hf _ (fun h0 => hk (by rw [h0, zero_pow (pow_pos (Fact.out : p.Prime).pos n).ne']))
    obtain ⟨c, rfl⟩ := h
    refine ⟨n + e, ?_⟩
    rw [Nat.mul_div_cancel_left _ (pow_pos (Fact.out : p.Prime).pos n)] at he
    rw [he, pow_add]
  · exact absurd rfl hk

theorem isAdditiveSeries_of_mem_additiveElements {N : ℕ} (ψ : Fin N → E⟦X⟧) (hψ : ∀ i, IsAdditiveSeries p (ψ i)) {x : E⟦X⟧}
    (hx : x ∈ additiveElements (E := E) p ψ) : IsAdditiveSeries p x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨i, n⟩, rfl⟩ := hx
    exact isAdditiveSeries_pow_pow p (hψ i) n
  | zero => intro n hn; simp at hn
  | add x y _ _ hx hy =>
    intro n hn
    rw [map_add] at hn
    by_cases h : coeff n x = 0
    · rw [h, zero_add] at hn; exact hy n hn
    · exact hx n h
  | smul c x _ hx =>
    intro n hn
    rw [map_smul, smul_eq_mul] at hn
    exact hx n (right_ne_zero_of_mul hn)

theorem coeff_zero_eq_zero_of_isAdditiveSeries {f : E⟦X⟧} (hf : IsAdditiveSeries p f) : coeff 0 f = 0 := by
  by_contra h
  obtain ⟨e, he⟩ := hf 0 h
  exact (pow_pos (Fact.out : p.Prime).pos e).ne' he.symm

end
end
end Desingularization.SemistableReduction.AnalyticFrames.AdditiveSeries
