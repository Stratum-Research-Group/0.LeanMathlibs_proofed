import Desingularization.BoundedPowerSeries.GeneratorPowBasis

open Module Submodule

namespace Desingularization.PolydiscAutomorphisms.FrobeniusFiltration

noncomputable section
variable {E : Type*} {Rg : Type*} [Field E] [CommRing Rg] [Algebra E Rg] (p : ℕ) [Fact p.Prime]

def truncMonomial {r : ℕ} (β : Fin r → Rg) (k : Fin r → Fin p) : Rg := ∏ j, β j ^ (k j : ℕ)

def spanMulTruncMonomial {r : ℕ} (P : Subalgebra E Rg) (β : Fin r → Rg) : Submodule E Rg :=
  span E {y | ∃ x ∈ P, ∃ k : Fin r → Fin p, y = x * truncMonomial p β k}

variable {r : ℕ} (P : Subalgebra E Rg) (β : Fin r → Rg)
  (hβ : ∀ j, β j ^ p ∈ Subalgebra.toSubmodule P ⊔ span E (Set.range β))

theorem truncMonomial_eq_pow_mul_prod_erase (k : Fin r → Fin p) (j : Fin r) :
    truncMonomial p β k = β j ^ (k j : ℕ) * ∏ i ∈ Finset.univ.erase j, β i ^ (k i : ℕ) :=
  (Finset.mul_prod_erase Finset.univ (fun i => β i ^ (k i : ℕ)) (Finset.mem_univ j)).symm

theorem prod_erase_update_pow [DecidableEq (Fin r)] (k : Fin r → Fin p) (j : Fin r) (a : Fin p) :
    ∏ i ∈ Finset.univ.erase j, β i ^ ((Function.update k j a i : Fin p) : ℕ) =
      ∏ i ∈ Finset.univ.erase j, β i ^ (k i : ℕ) :=
  Finset.prod_congr rfl (fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])

theorem truncMonomial_update_succ (k : Fin r → Fin p) (j : Fin r) (h : (k j : ℕ) + 1 < p) :
    truncMonomial p β (Function.update k j ⟨k j + 1, h⟩) = truncMonomial p β k * β j := by
  classical
  rw [truncMonomial_eq_pow_mul_prod_erase p β _ j, truncMonomial_eq_pow_mul_prod_erase p β k j, prod_erase_update_pow, Function.update_self, pow_succ]
  ring

theorem truncMonomial_mul_eq_update_zero_mul_pow (k : Fin r → Fin p) (j : Fin r) (h : (k j : ℕ) + 1 = p) :
    truncMonomial p β k * β j = truncMonomial p β (Function.update k j ⟨0, (Fact.out : p.Prime).pos⟩) * β j ^ p := by
  classical
  rw [truncMonomial_eq_pow_mul_prod_erase p β (Function.update k j ⟨0, (Fact.out : p.Prime).pos⟩) j, truncMonomial_eq_pow_mul_prod_erase p β k j,
    prod_erase_update_pow, Function.update_self, show β j ^ p = β j ^ ((k j : ℕ) + 1) by rw [h], pow_succ]
  simp only [pow_zero]
  ring

theorem sum_update_zero_add (k : Fin r → Fin p) (j : Fin r) :
    ∑ i, ((Function.update k j ⟨0, (Fact.out : p.Prime).pos⟩ i : Fin p) : ℕ) + k j = ∑ i, (k i : ℕ) := by
  classical
  rw [← Finset.add_sum_erase Finset.univ
      (fun i => ((Function.update k j ⟨0, (Fact.out : p.Prime).pos⟩ i : Fin p) : ℕ)) (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ (fun i => (k i : ℕ)) (Finset.mem_univ j)]
  rw [Finset.sum_congr rfl (fun i hi => by
    show ((Function.update k j ⟨0, (Fact.out : p.Prime).pos⟩ i : Fin p) : ℕ) = (k i : ℕ)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])]
  simp only [Function.update_self]
  ring

theorem mul_truncMonomial_mem_spanMulTruncMonomial (x : Rg) (hx : x ∈ P) (k : Fin r → Fin p) : x * truncMonomial p β k ∈ spanMulTruncMonomial p P β :=
  subset_span ⟨x, hx, k, rfl⟩

include hβ in
theorem mul_truncMonomial_mul_mem_spanMulTruncMonomial : ∀ D, ∀ k : Fin r → Fin p, ∑ i, (k i : ℕ) ≤ D → ∀ x ∈ P, ∀ j,
    x * truncMonomial p β k * β j ∈ spanMulTruncMonomial p P β := by
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
  intro k hk x hx j
  by_cases h : (k j : ℕ) + 1 < p
  · rw [mul_assoc, ← truncMonomial_update_succ p β k j h]; exact mul_truncMonomial_mem_spanMulTruncMonomial p P β x hx _
  · have h' : (k j : ℕ) + 1 = p := by have := (k j).2; omega
    have hsz := sum_update_zero_add p k j
    have hp := (Fact.out : p.Prime).two_le
    rw [mul_assoc, truncMonomial_mul_eq_update_zero_mul_pow p β k j h']
    have hk' : ∑ i, ((Function.update k j ⟨0, (Fact.out : p.Prime).pos⟩ i : Fin p) : ℕ) < D := by
      omega
    obtain ⟨y, hy, w, hw, hyw⟩ := mem_sup.1 (hβ j)
    rw [← hyw, mul_add, mul_add]
    refine add_mem ?_ ?_
    · rw [show x * (truncMonomial p β (Function.update k j ⟨0, (Fact.out : p.Prime).pos⟩) * y) =
        (x * y) * truncMonomial p β (Function.update k j ⟨0, (Fact.out : p.Prime).pos⟩) by ring]
      exact mul_truncMonomial_mem_spanMulTruncMonomial p P β _ (P.mul_mem hx hy) _
    · clear hyw
      induction hw using Submodule.span_induction with
      | mem w hw' =>
        obtain ⟨i, rfl⟩ := hw'
        rw [← mul_assoc]
        exact ih _ hk' _ le_rfl x hx i
      | zero => rw [mul_zero, mul_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [mul_add, mul_add]; exact add_mem ha hb
      | smul c a _ ha => rw [mul_smul_comm, mul_smul_comm]; exact smul_mem _ _ ha

include hβ in
theorem generator_mul_mem_spanMulTruncMonomial (j : Fin r) {y : Rg} (hy : y ∈ spanMulTruncMonomial p P β) : β j * y ∈ spanMulTruncMonomial p P β := by
  induction hy using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, hx, k, rfl⟩ := hw
    rw [mul_comm]; exact mul_truncMonomial_mul_mem_spanMulTruncMonomial p P β hβ _ k le_rfl x hx j
  | zero => rw [mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact smul_mem _ _ ha

theorem mul_mem_spanMulTruncMonomial_of_mem {x : Rg} (hx : x ∈ P) {y : Rg} (hy : y ∈ spanMulTruncMonomial p P β) : x * y ∈ spanMulTruncMonomial p P β := by
  induction hy using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x', hx', k, rfl⟩ := hw
    rw [← mul_assoc]; exact mul_truncMonomial_mem_spanMulTruncMonomial p P β _ (P.mul_mem hx hx') k
  | zero => rw [mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact smul_mem _ _ ha

theorem one_mem_spanMulTruncMonomial : (1 : Rg) ∈ spanMulTruncMonomial p P β := by
  have := mul_truncMonomial_mem_spanMulTruncMonomial p P β 1 P.one_mem (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)
  simpa [truncMonomial] using this

include hβ in
theorem mem_spanMulTruncMonomial_of_mem_adjoin {f : Rg} (hf : f ∈ Algebra.adjoin E ((P : Set Rg) ∪ Set.range β)) :
    f ∈ spanMulTruncMonomial p P β := by
  suffices H : ∀ y ∈ spanMulTruncMonomial p P β, f * y ∈ spanMulTruncMonomial p P β by
    simpa using H 1 (one_mem_spanMulTruncMonomial p P β)
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨j, rfl⟩
    · exact fun y hy => mul_mem_spanMulTruncMonomial_of_mem p P β hx hy
    · exact fun y hy => generator_mul_mem_spanMulTruncMonomial p P β hβ j hy
  | algebraMap c => exact fun y hy => by rw [← Algebra.smul_def]; exact smul_mem _ _ hy
  | add a b _ _ ha hb => exact fun y hy => by rw [add_mul]; exact add_mem (ha y hy) (hb y hy)
  | mul a b _ _ ha hb => exact fun y hy => by rw [mul_assoc]; exact ha _ (hb y hy)

theorem exists_sum_mul_truncMonomial_of_mem {f : Rg} (hf : f ∈ spanMulTruncMonomial p P β) :
    ∃ x : (Fin r → Fin p) → Rg, (∀ k, x k ∈ P) ∧ f = ∑ k, x k * truncMonomial p β k := by
  classical
  induction hf using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, hx, k, rfl⟩ := hw
    refine ⟨fun k' => if k' = k then x else 0, fun k' => by by_cases hk : k' = k <;> simp [hk, hx, P.zero_mem], ?_⟩
    rw [Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (by simp)]
    simp
  | zero => exact ⟨0, fun _ => P.zero_mem, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    refine ⟨x + y, fun k => P.add_mem (hx k) (hy k), ?_⟩
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp [add_mul]
  | smul c a _ ha =>
    obtain ⟨x, hx, rfl⟩ := ha
    refine ⟨c • x, fun k => P.smul_mem (hx k) c, ?_⟩
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp

end
end Desingularization.PolydiscAutomorphisms.FrobeniusFiltration
