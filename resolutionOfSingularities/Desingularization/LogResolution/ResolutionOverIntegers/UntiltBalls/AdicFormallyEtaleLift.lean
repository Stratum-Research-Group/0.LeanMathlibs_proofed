import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift

variable {R : Type*} [CommRing R]

theorem smodEq_pow_smul_top_iff_sub_mem (I : Ideal R) (n : ℕ) (a b : R) :
    a ≡ b [SMOD (I ^ n • ⊤ : Submodule R R)] ↔ a - b ∈ I ^ n := by
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]

theorem mem_span_singleton_pow_iff_pow_dvd (x a : R) (m : ℕ) : a ∈ Ideal.span {x} ^ m ↔ x ^ m ∣ a := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]

theorem pow_dvd_sum_range_sub_sum_range (x : R) (a : ℕ → R) {m n : ℕ} (h : m ≤ n) :
    x ^ m ∣ (∑ k ∈ Finset.range n, x ^ k * a k) - ∑ k ∈ Finset.range m, x ^ k * a k := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_range_succ, add_sub_right_comm]
    exact dvd_add ih (dvd_mul_of_dvd_left (pow_dvd_pow _ hmn) _)

theorem isPrecomplete_span_pair (x y : R) (hx : IsPrecomplete (Ideal.span {x}) R)
    (hy : IsPrecomplete (Ideal.span {y}) R) : IsPrecomplete (Ideal.span {x, y}) R := by
  refine ⟨fun f hf => ?_⟩
  have hJ : Ideal.span ({x, y} : Set R) = Ideal.span {x} ⊔ Ideal.span {y} := Ideal.span_insert _ _
  have hxJ : Ideal.span {x} ≤ Ideal.span ({x, y} : Set R) := by rw [hJ]; exact le_sup_left
  have hyJ : Ideal.span {y} ≤ Ideal.span ({x, y} : Set R) := by rw [hJ]; exact le_sup_right
  have hf' : ∀ m n, m ≤ n → f m - f n ∈ Ideal.span ({x, y} : Set R) ^ m :=
    fun m n h => (smodEq_pow_smul_top_iff_sub_mem _ m _ _).1 (hf h)
  have hsplit : ∀ k, ∃ a b : R, f (2 * (k + 1)) - f (2 * k) = x ^ k * a + y ^ k * b := by
    intro k
    have h1 : f (2 * (k + 1)) - f (2 * k) ∈ Ideal.span ({x, y} : Set R) ^ (k + k) := by
      rw [← two_mul, ← neg_sub, Ideal.neg_mem_iff]
      exact hf' _ _ (by omega)
    rw [hJ] at h1
    obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.1 (Ideal.sup_pow_add_le_pow_sup_pow h1)
    obtain ⟨a, ha⟩ := (mem_span_singleton_pow_iff_pow_dvd x u k).1 hu
    obtain ⟨b, hb⟩ := (mem_span_singleton_pow_iff_pow_dvd y w k).1 hw
    exact ⟨a, b, by rw [← huw, ha, hb]⟩
  choose a b hab using hsplit
  obtain ⟨La, hLa⟩ := hx.prec (f := fun n => ∑ k ∈ Finset.range n, x ^ k * a k)
    (fun {m n} h => by
      rw [smodEq_pow_smul_top_iff_sub_mem, mem_span_singleton_pow_iff_pow_dvd, ← dvd_neg, neg_sub]; exact pow_dvd_sum_range_sub_sum_range x a h)
  obtain ⟨Lb, hLb⟩ := hy.prec (f := fun n => ∑ k ∈ Finset.range n, y ^ k * b k)
    (fun {m n} h => by
      rw [smodEq_pow_smul_top_iff_sub_mem, mem_span_singleton_pow_iff_pow_dvd, ← dvd_neg, neg_sub]; exact pow_dvd_sum_range_sub_sum_range y b h)
  have htel : ∀ n, f (2 * n) = f 0 + (∑ k ∈ Finset.range n, x ^ k * a k) +
      ∑ k ∈ Finset.range n, y ^ k * b k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linear_combination (hab n) + ih
  refine ⟨f 0 + La + Lb, fun n => ?_⟩
  rw [smodEq_pow_smul_top_iff_sub_mem]
  have e : f n - (f 0 + La + Lb) = (f n - f (2 * n)) +
      ((∑ k ∈ Finset.range n, x ^ k * a k) - La) + ((∑ k ∈ Finset.range n, y ^ k * b k) - Lb) := by
    rw [htel n]; ring
  rw [e]
  refine Ideal.add_mem _ (Ideal.add_mem _ (hf' _ _ (by omega)) ?_) ?_
  · exact Ideal.pow_right_mono hxJ n ((smodEq_pow_smul_top_iff_sub_mem _ n _ _).1 (hLa n))
  · exact Ideal.pow_right_mono hyJ n ((smodEq_pow_smul_top_iff_sub_mem _ n _ _).1 (hLb n))

theorem exists_limit_of_sub_mem_span_mul_pow (J : Ideal R) (hJ : IsPrecomplete J R) (ξ : R) (x : ℕ → R)
    (hx : ∀ m, x (m + 1) - x m ∈ Ideal.span {ξ} * J ^ m) :
    ∃ L, ∀ n, L - x n ∈ Ideal.span {ξ} * J ^ n := by
  choose z hz hzx using fun m => Ideal.mem_span_singleton_mul.1 (hx m)
  have hc : ∀ {m n : ℕ}, m ≤ n →
      (∑ k ∈ Finset.range n, z k) - (∑ k ∈ Finset.range m, z k) ∈ J ^ m := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      rw [Finset.sum_range_succ, add_sub_right_comm]
      exact Ideal.add_mem _ ih (Ideal.pow_le_pow_right hmn (hz n))
  obtain ⟨Y, hY⟩ := hJ.prec (f := fun n => ∑ k ∈ Finset.range n, z k)
    (fun {m n} h => by rw [smodEq_pow_smul_top_iff_sub_mem, ← Ideal.neg_mem_iff, neg_sub]; exact hc h)
  have htel : ∀ n, x n = x 0 + ξ * ∑ k ∈ Finset.range n, z k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, hzx n, ← add_assoc, ← ih]; ring
  refine ⟨x 0 + ξ * Y, fun n => ?_⟩
  refine Ideal.mem_span_singleton_mul.2 ⟨Y - ∑ k ∈ Finset.range n, z k, ?_, ?_⟩
  · rw [← Ideal.neg_mem_iff, neg_sub]; exact (smodEq_pow_smul_top_iff_sub_mem _ n _ _).1 (hY n)
  · rw [htel n]; ring

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift
