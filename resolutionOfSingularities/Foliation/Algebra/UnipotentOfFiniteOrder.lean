import Mathlib

namespace Foliation.Algebra

theorem eq_pow_succ_mul_pow_of_eq_sq_mul {A : Type*} [Monoid A] {a h : A} (hx : a = a ^ 2 * h) :
    ∀ k : ℕ, a = a ^ (k + 1) * h ^ k
  | 0 => by simp
  | k + 1 => by
    have e1 : a ^ (k + 1 + 1) * h ^ (k + 1) = a ^ k * (a ^ 2 * h) * h ^ k := by
      rw [show k + 1 + 1 = k + 2 from rfl, pow_add, pow_succ' h k]
      simp only [mul_assoc]
    rw [e1, ← hx, ← pow_succ]
    exact eq_pow_succ_mul_pow_of_eq_sq_mul hx k

theorem exists_sub_one_eq_sq_mul_of_pow_eq_one {F M : Type*} [Field F] [CharZero F] [AddCommGroup M] [Module F M]
    (T : Module.End F M) {n : ℕ} (hn : 0 < n) (hT : T ^ n = 1) :
    ∃ H : Module.End F M, T - 1 = (T - 1) ^ 2 * H ∧
      ∀ Q : Submodule F M, (∀ v ∈ Q, T v ∈ Q) → ∀ v ∈ Q, H v ∈ Q := by

  set G : Module.End F M := ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, T ^ j with hG
  have hsum : ∑ i ∈ Finset.range n, T ^ i = (n : Module.End F M) + (T - 1) * G := by
    have : ∀ i, T ^ i = 1 + (T - 1) * ∑ j ∈ Finset.range i, T ^ j := by
      intro i; rw [mul_geom_sum]; abel
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, hG, Finset.mul_sum]
    simp
  have h0 : (T - 1) * ((n : Module.End F M) + (T - 1) * G) = 0 := by
    rw [← hsum, mul_geom_sum, hT, sub_self]
  have hn' : (n : F) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨-((n : F)⁻¹ • G), ?_, ?_⟩
  · rw [mul_add, ← Nat.cast_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul F] at h0
    have h1 : (n : F) • (T - 1) = -((T - 1) ^ 2 * G) := by
      rw [sq, mul_assoc]; exact eq_neg_of_add_eq_zero_left h0
    rw [mul_neg, mul_smul_comm, ← smul_neg, ← h1, smul_smul, inv_mul_cancel₀ hn', one_smul]
  · intro Q hQ v hv
    have hpow : ∀ j, ∀ w ∈ Q, (T ^ j) w ∈ Q := by
      intro j; induction j with
      | zero => intro w hw; simpa using hw
      | succ j ih => intro w hw; rw [pow_succ', Module.End.mul_apply]; exact hQ _ (ih w hw)
    simp only [LinearMap.neg_apply, LinearMap.smul_apply, hG, LinearMap.sum_apply]
    exact Q.neg_mem (Q.smul_mem _ (Q.sum_mem fun i _ => Q.sum_mem fun j _ => hpow j v hv))

theorem sub_one_apply_mem_of_pow_eq_one_of_sub_one_pow_apply_mem {F M : Type*} [Field F] [CharZero F] [AddCommGroup M] [Module F M]
    (T : Module.End F M) {n : ℕ} (hn : 0 < n) (hT : T ^ n = 1)
    (Q P : Submodule F M) (hQ : ∀ v ∈ Q, T v ∈ Q) {N : ℕ}
    (hN : ∀ v ∈ Q, ((T - 1) ^ N) v ∈ P) :
    ∀ v ∈ Q, (T - 1) v ∈ P := by
  obtain ⟨H, hH, hHQ⟩ := exists_sub_one_eq_sq_mul_of_pow_eq_one T hn hT
  have hHQ' := hHQ Q hQ
  have hsubQ : ∀ w ∈ Q, (T - 1) w ∈ Q := by
    intro w hw; rw [LinearMap.sub_apply, Module.End.one_apply]; exact Q.sub_mem (hQ w hw) hw
  have hHpow : ∀ k, ∀ w ∈ Q, (H ^ k) w ∈ Q := by
    intro k; induction k with
    | zero => intro w hw; simpa using hw
    | succ k ih => intro w hw; rw [pow_succ', Module.End.mul_apply]; exact hHQ' _ (ih w hw)
  intro v hv
  rw [eq_pow_succ_mul_pow_of_eq_sq_mul hH N, pow_succ, Module.End.mul_apply, Module.End.mul_apply]
  exact hN _ (hsubQ _ (hHpow N v hv))

theorem eq_one_of_pow_eq_one_of_sub_one_pow_eq_zero {F M : Type*} [Field F] [CharZero F] [AddCommGroup M] [Module F M]
    (T : Module.End F M) {n m : ℕ} (hn : 0 < n) (hT : T ^ n = 1) (hm : (T - 1) ^ m = 0) :
    T = 1 := by
  have h := sub_one_apply_mem_of_pow_eq_one_of_sub_one_pow_apply_mem T hn hT ⊤ ⊥ (fun _ _ => Submodule.mem_top) (N := m)
    (fun v _ => by rw [hm]; exact Submodule.zero_mem _)
  rw [← sub_eq_zero]
  ext v
  simpa using h v Submodule.mem_top

theorem addMonoidEnd_eq_one_of_pow_eq_one_of_sub_one_pow_eq_zero {M : Type*} [AddCommGroup M] [Module ℚ M] (σ : AddMonoid.End M) {n m : ℕ}
    (hn : 0 < n) (hσ : σ ^ n = 1) (hm : (σ - 1) ^ m = 0) : σ = 1 := by
  set T : Module.End ℚ M := (σ : M →+ M).toRatLinearMap with hTdef
  have hpow : ∀ (φ : AddMonoid.End M) (k : ℕ) (v : M),
      (((φ : M →+ M).toRatLinearMap) ^ k) v = (φ ^ k) v := by
    intro φ k v
    rw [Module.End.pow_apply, AddMonoid.End.coe_pow]
    rfl
  have hsub : T - 1 = ((σ - 1 : AddMonoid.End M) : M →+ M).toRatLinearMap := by
    ext v; rfl
  have hT : T ^ n = 1 := by
    ext v; rw [hpow, hσ]; rfl
  have hTm : (T - 1) ^ m = 0 := by
    ext v; rw [hsub, hpow, hm]; rfl
  have := eq_one_of_pow_eq_one_of_sub_one_pow_eq_zero T hn hT hTm
  ext v
  have h2 : T v = v := by simpa using congrArg (fun f : Module.End ℚ M => f v) this
  exact h2

end Foliation.Algebra
