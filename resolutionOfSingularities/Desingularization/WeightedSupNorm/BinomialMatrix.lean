import Mathlib

open Finset

universe u
namespace Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm

section
variable {n p : ℕ} [hp : Fact p.Prime] {H : Type u} [CommRing H] [CharP H p]

def binomialMatrix (β : Fin n → H) (I K : Fin n → Fin p) : H :=
  ∏ s, ((Nat.choose (I s) (K s) : ℕ) : H) * β s ^ ((I s : ℕ) - K s)

lemma natCast_pow_char_eq (c : ℕ) : ((c : ℕ) : H) ^ p = c := by
  have : ExpChar H p := ExpChar.prime hp.out
  rw [← frobenius_def, map_natCast]

lemma add_pow_eq_sum_fin_choose (x y : H) (i : Fin p) :
    (x + y) ^ (i : ℕ) = ∑ k : Fin p, ((Nat.choose i k : ℕ) : H) * y ^ ((i : ℕ) - k) * x ^ (k : ℕ) := by
  rw [add_pow, Fin.sum_univ_eq_sum_range (fun k => ((Nat.choose i k : ℕ) : H) * y ^ ((i : ℕ) - k) * x ^ k)]
  have h := Finset.sum_subset (f := fun k => ((Nat.choose i k : ℕ) : H) * y ^ ((i : ℕ) - k) * x ^ k)
    (s₁ := Finset.range ((i : ℕ) + 1)) (s₂ := Finset.range p)
    (fun k hk => Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hk) i.2))
    (fun k _ hk => by
      rw [Finset.mem_range, not_lt] at hk
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul])
  rw [← h]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma prod_add_pow_eq_sum_binomialMatrix (u β : Fin n → H) (I : Fin n → Fin p) :
    ∏ s, (u s + β s ^ p) ^ (I s : ℕ) = ∑ K : Fin n → Fin p, (∏ s, u s ^ (K s : ℕ)) * binomialMatrix β I K ^ p := by
  simp_rw [add_pow_eq_sum_fin_choose]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [binomialMatrix, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [mul_pow, natCast_pow_char_eq, ← pow_mul, ← pow_mul, mul_comm p]
  ring

theorem sum_prod_add_pow_mul_pow_eq (u β : Fin n → H) (a : (Fin n → Fin p) → H) :
    ∑ I, (∏ s, (u s + β s ^ p) ^ (I s : ℕ)) * a I ^ p =
      ∑ K, (∏ s, u s ^ (K s : ℕ)) * (∑ I, binomialMatrix β I K * a I) ^ p := by
  simp_rw [prod_add_pow_eq_sum_binomialMatrix, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [sum_pow_char, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [mul_pow]; ring

lemma binomialMatrix_self (β : Fin n → H) (K : Fin n → Fin p) : binomialMatrix β K K = 1 := by
  simp [binomialMatrix]

lemma binomialMatrix_eq_zero_of_lt (β : Fin n → H) {I K : Fin n → Fin p} (s : Fin n) (h : (I s : ℕ) < K s) :
    binomialMatrix β I K = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ s) (by rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul])

end

section
variable {n p : ℕ} [hp : Fact p.Prime] {H : Type u} [NormedField H] [IsUltrametricDist H] [CharP H p]

lemma norm_binomialMatrix_le_one {β : Fin n → H} (hβ : ∀ s, ‖β s‖ ≤ 1) (I K : Fin n → Fin p) : ‖binomialMatrix β I K‖ ≤ 1 := by
  rw [binomialMatrix, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun s _ => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (IsUltrametricDist.norm_natCast_le_one H _) (pow_nonneg (norm_nonneg _) _)
    (pow_le_one₀ (norm_nonneg _) (hβ s))

def reducedDegree (J : Fin n → Fin p) : ℕ := ∑ s, (J s : ℕ)

lemma reducedDegree_le (J : Fin n → Fin p) : reducedDegree J ≤ n * p := by
  calc reducedDegree J ≤ ∑ _s : Fin n, p := Finset.sum_le_sum fun s _ => (J s).2.le
    _ = n * p := by simp

theorem norm_le_of_norm_sum_binomialMatrix_mul_le {β : Fin n → H} (hβ : ∀ s, ‖β s‖ ≤ 1) (a : (Fin n → Fin p) → H) {B : ℝ}
    (hB : ∀ K, ‖∑ I, binomialMatrix β I K * a I‖ ≤ B) : ∀ J, ‖a J‖ ≤ B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (fun _ => ⟨0, hp.out.pos⟩))
  suffices h : ∀ m, ∀ J, n * p - reducedDegree J = m → ‖a J‖ ≤ B from fun J => h _ J rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro J hJ
    have hsplit : a J = (∑ I, binomialMatrix β I J * a I) - ∑ I ∈ Finset.univ.erase J, binomialMatrix β I J * a I := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ J), binomialMatrix_self, one_mul, add_sub_cancel_right]
    rw [hsplit, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hB J) ?_)
    rw [norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB0 fun I hI => ?_
    have hNe : I ≠ J := Finset.ne_of_mem_erase hI
    by_cases hle : ∀ s, (J s : ℕ) ≤ I s
    · obtain ⟨s, hs⟩ : ∃ s, I s ≠ J s := by
        by_contra h; push Not at h; exact hNe (funext h)
      have hlt : reducedDegree J < reducedDegree I := Finset.sum_lt_sum (fun s _ => hle s)
        ⟨s, Finset.mem_univ _, lt_of_le_of_ne (hle s) (fun h => hs (Fin.ext h).symm)⟩
      have hI' := reducedDegree_le I
      have := ih (n * p - reducedDegree I) (by omega) I rfl
      rw [norm_mul]
      calc ‖binomialMatrix β I J‖ * ‖a I‖ ≤ 1 * B :=
            mul_le_mul (norm_binomialMatrix_le_one hβ I J) this (norm_nonneg _) zero_le_one
        _ = B := one_mul B
    · push Not at hle
      obtain ⟨s, hs⟩ := hle
      rw [binomialMatrix_eq_zero_of_lt β s hs, zero_mul, norm_zero]; exact hB0

end
end Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm
