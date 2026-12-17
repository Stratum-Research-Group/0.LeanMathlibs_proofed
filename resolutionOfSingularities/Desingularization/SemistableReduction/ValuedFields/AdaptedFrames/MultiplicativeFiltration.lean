import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.TruncatedExponential
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ElementaryMatrixFiltration

variable (p : ℕ) [Fact p.Prime] {κ A : Type u} [Field κ] [CharP κ p] [CommRing A] [Algebra κ A]

structure AntitoneMulFiltration (L : ℕ → Submodule κ A) (K : ℕ) : Prop where
  top : L 0 = ⊤
  anti : ∀ k, L (k + 1) ≤ L k
  mul : ∀ i j x y, x ∈ L i → y ∈ L j → x * y ∈ L (i + j)
  bot : L K = ⊥

structure Filtration (L : ℕ → Submodule κ A) (K : ℕ) : Prop extends AntitoneMulFiltration L K where
  pz : ∀ x ∈ L 1, x ^ p = 0

variable {p} {L : ℕ → Submodule κ A} {K : ℕ}

lemma AntitoneMulFiltration.le (hL : AntitoneMulFiltration L K) {i j : ℕ} (h : i ≤ j) : L j ≤ L i :=
  (antitone_nat_of_succ_le hL.anti) h

lemma AntitoneMulFiltration.pow_mem (hL : AntitoneMulFiltration L K) {k : ℕ} {y : A} (hy : y ∈ L k) (n : ℕ) (hn : 1 ≤ n) :
    y ^ n ∈ L (n * k) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using hy
    · rw [pow_succ, Nat.succ_mul]; exact hL.mul _ _ _ _ (ih hm) hy

lemma AntitoneMulFiltration.truncatedExp_sub (hL : AntitoneMulFiltration L K) {k : ℕ} {y : A} (hy : y ∈ L (k + 1)) :
    expTruncated p (κ := κ) y - 1 - y ∈ L (k + 2) := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := (Fact.out : p.Prime).two_le; omega⟩
  unfold expTruncated
  rw [hq, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [zero_add, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_zero,
    pow_one]
  have key : ∑ n ∈ Finset.range q, ((((n + 1 + 1).factorial : ℕ) : κ))⁻¹ • y ^ (n + 1 + 1) ∈ L (k + 2) := by
    refine Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ ?_
    exact hL.le (by nlinarith) (hL.pow_mem hy (n + 1 + 1) (by omega))
  convert key using 1
  abel

lemma AntitoneMulFiltration.truncatedExp_sub_one (hL : AntitoneMulFiltration L K) {k : ℕ} {y : A} (hy : y ∈ L (k + 1)) :
    expTruncated p (κ := κ) y - 1 ∈ L (k + 1) := by
  have := (hL.le (by omega : k + 1 ≤ k + 2)) (hL.truncatedExp_sub (κ := κ) hy)
  have h2 := Submodule.add_mem _ this hy
  simpa using h2

lemma AntitoneMulFiltration.prod_congr (hL : AntitoneMulFiltration L K) {ι : Type*} (k : ℕ) (s : Finset ι) (f u : ι → A)
    (hu : ∀ i ∈ s, u i ∈ L (k + 1)) (hf : ∀ i ∈ s, f i - 1 - u i ∈ L (k + 2)) :
    ∏ i ∈ s, f i - 1 - ∑ i ∈ s, u i ∈ L (k + 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hR := ih (fun i hi => hu i (Finset.mem_insert_of_mem hi)) (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hua := hu a (Finset.mem_insert_self _ _)
    have hra := hf a (Finset.mem_insert_self _ _)
    have hU : ∑ i ∈ s, u i ∈ L (k + 1) := Submodule.sum_mem _ fun i hi => hu i (Finset.mem_insert_of_mem hi)
    set P := ∏ i ∈ s, f i
    set U := ∑ i ∈ s, u i
    have e : f a * P - 1 - (u a + U) = (P - 1 - U) + u a * U + u a * (P - 1 - U) + (f a - 1 - u a) * P := by ring
    rw [e]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ hR ?_) ?_) ?_
    · exact hL.le (by omega) (hL.mul _ _ _ _ hua hU)
    · exact hL.le (by omega) (hL.mul _ _ _ _ hua hR)
    · have hP : P ∈ L 0 := by rw [hL.top]; trivial
      simpa using hL.mul _ _ _ _ hra hP

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ElementaryMatrixFiltration
