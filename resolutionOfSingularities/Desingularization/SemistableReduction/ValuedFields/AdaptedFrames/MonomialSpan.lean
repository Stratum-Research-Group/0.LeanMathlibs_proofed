import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.LevelSetBound
open Module Submodule

namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LinearIndependenceModulo

noncomputable section
variable {E : Type*} {Rg : Type*} [Field E] [CommRing Rg] [Algebra E Rg] (p : ℕ) [Fact p.Prime]

def baseMonomial {r : ℕ} (β : Fin r → Rg) (k : Fin r → Fin p) : Rg := ∏ j, β j ^ (k j : ℕ)

def monomialSpan {r : ℕ} (P : Subalgebra E Rg) (β : Fin r → Rg) : Submodule E Rg :=
  span E {y | ∃ x ∈ P, ∃ k : Fin r → Fin p, y = x * baseMonomial p β k}

variable {r : ℕ} (P : Subalgebra E Rg) (β : Fin r → Rg)
  (hβ : ∀ j, β j ^ p ∈ Subalgebra.toSubmodule P ⊔ span E (Set.range β))

theorem basisMonomial_erase (k : Fin r → Fin p) (j : Fin r) :
    baseMonomial p β k = β j ^ (k j : ℕ) * ∏ i ∈ Finset.univ.erase j, β i ^ (k i : ℕ) :=
  (Finset.mul_prod_erase Finset.univ (fun i => β i ^ (k i : ℕ)) (Finset.mem_univ j)).symm

theorem prod_erase_update [DecidableEq (Fin r)] (k : Fin r → Fin p) (j : Fin r) (a : Fin p) :
    ∏ i ∈ Finset.univ.erase j, β i ^ ((Function.update k j a i : Fin p) : ℕ) =
      ∏ i ∈ Finset.univ.erase j, β i ^ (k i : ℕ) :=
  Finset.prod_congr rfl (fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])

theorem basisMonomial_update (k : Fin r → Fin p) (j : Fin r) (h : (k j : ℕ) + 1 < p) :
    baseMonomial p β (Function.update k j ⟨k j + 1, h⟩) = baseMonomial p β k * β j := by
  classical
  rw [basisMonomial_erase p β _ j, basisMonomial_erase p β k j, prod_erase_update, Function.update_self, pow_succ]
  ring

theorem basisMonomial_top (k : Fin r → Fin p) (j : Fin r) (h : (k j : ℕ) + 1 = p) :
    baseMonomial p β k * β j = baseMonomial p β (Function.update k j ⟨0, (Fact.out : p.Prime).pos⟩) * β j ^ p := by
  classical
  rw [basisMonomial_erase p β (Function.update k j ⟨0, (Fact.out : p.Prime).pos⟩) j, basisMonomial_erase p β k j,
    prod_erase_update, Function.update_self, show β j ^ p = β j ^ ((k j : ℕ) + 1) by rw [h], pow_succ]
  simp only [pow_zero]
  ring

theorem sum_update_zero (k : Fin r → Fin p) (j : Fin r) :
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

theorem mem_monomialSpan (x : Rg) (hx : x ∈ P) (k : Fin r → Fin p) : x * baseMonomial p β k ∈ monomialSpan p P β :=
  subset_span ⟨x, hx, k, rfl⟩

include hβ in
theorem mul_basisMonomial : ∀ D, ∀ k : Fin r → Fin p, ∑ i, (k i : ℕ) ≤ D → ∀ x ∈ P, ∀ j,
    x * baseMonomial p β k * β j ∈ monomialSpan p P β := by
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
  intro k hk x hx j
  by_cases h : (k j : ℕ) + 1 < p
  · rw [mul_assoc, ← basisMonomial_update p β k j h]; exact mem_monomialSpan p P β x hx _
  · have h' : (k j : ℕ) + 1 = p := by have := (k j).2; omega
    have hsz := sum_update_zero p k j
    have hp := (Fact.out : p.Prime).two_le
    rw [mul_assoc, basisMonomial_top p β k j h']
    have hk' : ∑ i, ((Function.update k j ⟨0, (Fact.out : p.Prime).pos⟩ i : Fin p) : ℕ) < D := by
      omega
    obtain ⟨y, hy, w, hw, hyw⟩ := mem_sup.1 (hβ j)
    rw [← hyw, mul_add, mul_add]
    refine add_mem ?_ ?_
    · rw [show x * (baseMonomial p β (Function.update k j ⟨0, (Fact.out : p.Prime).pos⟩) * y) =
        (x * y) * baseMonomial p β (Function.update k j ⟨0, (Fact.out : p.Prime).pos⟩) by ring]
      exact mem_monomialSpan p P β _ (P.mul_mem hx hy) _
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
theorem generator_mul_mem (j : Fin r) {y : Rg} (hy : y ∈ monomialSpan p P β) : β j * y ∈ monomialSpan p P β := by
  induction hy using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, hx, k, rfl⟩ := hw
    rw [mul_comm]; exact mul_basisMonomial p P β hβ _ k le_rfl x hx j
  | zero => rw [mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact smul_mem _ _ ha

theorem polynomial_mul_mem {x : Rg} (hx : x ∈ P) {y : Rg} (hy : y ∈ monomialSpan p P β) : x * y ∈ monomialSpan p P β := by
  induction hy using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x', hx', k, rfl⟩ := hw
    rw [← mul_assoc]; exact mem_monomialSpan p P β _ (P.mul_mem hx hx') k
  | zero => rw [mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact smul_mem _ _ ha

theorem one_mem_monomialSpan : (1 : Rg) ∈ monomialSpan p P β := by
  have := mem_monomialSpan p P β 1 P.one_mem (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)
  simpa [baseMonomial] using this

include hβ in
theorem adjoin_le_monomialSpan {f : Rg} (hf : f ∈ Algebra.adjoin E ((P : Set Rg) ∪ Set.range β)) :
    f ∈ monomialSpan p P β := by
  suffices H : ∀ y ∈ monomialSpan p P β, f * y ∈ monomialSpan p P β by
    simpa using H 1 (one_mem_monomialSpan p P β)
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨j, rfl⟩
    · exact fun y hy => polynomial_mul_mem p P β hx hy
    · exact fun y hy => generator_mul_mem p P β hβ j hy
  | algebraMap c => exact fun y hy => by rw [← Algebra.smul_def]; exact smul_mem _ _ hy
  | add a b _ _ ha hb => exact fun y hy => by rw [add_mul]; exact add_mem (ha y hy) (hb y hy)
  | mul a b _ _ ha hb => exact fun y hy => by rw [mul_assoc]; exact ha _ (hb y hy)

theorem monomialSpan_repr {f : Rg} (hf : f ∈ monomialSpan p P β) :
    ∃ x : (Fin r → Fin p) → Rg, (∀ k, x k ∈ P) ∧ f = ∑ k, x k * baseMonomial p β k := by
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
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LinearIndependenceModulo
