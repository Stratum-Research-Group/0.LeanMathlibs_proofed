import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.EquivariantVarietiesWithBoundary
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.IntegralClosureIdealFiniteness
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} {K : Type u} [Field K] [Algebra k K]

theorem pow_le_pow_of_le {R : Subalgebra vk.integer K} {M N : Submodule R K} (h : M ≤ N) : ∀ i : ℕ, M ^ i ≤ N ^ i
  | 0 => by simp
  | i + 1 => by rw [pow_succ, pow_succ]; exact mul_le_mul' (pow_le_pow_of_le h i) h

theorem exists_finite_subset_of_mem_span_pow {R : Subalgebra vk.integer K} {T : Set K} (i : ℕ) {x : K} (hx : x ∈ ((Submodule.span R T) ^ i : Submodule R K)) :
    ∃ T0 ⊆ T, T0.Finite ∧ x ∈ ((Submodule.span R T0) ^ i : Submodule R K) := by
  induction i generalizing x with
  | zero => exact ⟨∅, Set.empty_subset _, Set.finite_empty, by simpa using hx⟩
  | succ i ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro m hm n hn
      obtain ⟨T1, h1, f1, hm1⟩ := ih hm
      obtain ⟨T2, h2, hn2⟩ := Submodule.mem_span_finite_of_mem_span hn
      refine ⟨T1 ∪ T2, Set.union_subset h1 h2, f1.union T2.finite_toSet, ?_⟩
      rw [pow_succ]
      exact Submodule.mul_mem_mul (pow_le_pow_of_le (Submodule.span_mono Set.subset_union_left) i hm1)
        (Submodule.span_mono Set.subset_union_right hn2)
    · rintro a b ⟨T1, h1, f1, ha⟩ ⟨T2, h2, f2, hb⟩
      refine ⟨T1 ∪ T2, Set.union_subset h1 h2, f1.union f2, ?_⟩
      exact add_mem (pow_le_pow_of_le (Submodule.span_mono Set.subset_union_left) _ ha)
        (pow_le_pow_of_le (Submodule.span_mono Set.subset_union_right) _ hb)

theorem exists_finite_subset_of_mem_integralClosureIdeal {R : Subalgebra vk.integer K} {T : Set K} {f : K} (h : f ∈ integralClosureIdeal R T) :
    ∃ T0 ⊆ T, T0.Finite ∧ f ∈ integralClosureIdeal R T0 := by
  obtain ⟨n, c, hn, hc, he⟩ := h
  choose S hS hSf hSc using fun i => exists_finite_subset_of_mem_span_pow i (hc i)
  refine ⟨⋃ i ∈ Finset.range (n + 1), S i, Set.iUnion₂_subset fun i _ => hS i,
    Set.Finite.biUnion (Finset.finite_toSet _) (fun i _ => hSf i), n, fun i => if i ≤ n then c i else 0, hn, fun i => ?_, ?_⟩
  · by_cases hi : i ≤ n
    · beta_reduce
      rw [if_pos hi]
      refine pow_le_pow_of_le (Submodule.span_mono ?_) i (hSc i)
      exact Set.subset_biUnion_of_mem (u := fun i => S i) (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
    · beta_reduce
      rw [if_neg hi]; exact zero_mem _
  · refine Eq.trans ?_ he
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    beta_reduce
    rw [if_pos (Nat.sub_le n i)]

theorem span_subset_span_of_le {A B : Subalgebra vk.integer K} (h : A ≤ B) (S : Set K) : span A S ⊆ span B S := by
  intro x hx
  refine Submodule.span_induction (p := fun x _ => x ∈ Submodule.span B S) (fun y hy => Submodule.subset_span hy) (zero_mem _)
    (fun _ _ _ _ ha hb => add_mem ha hb) (fun r y _ hy => ?_) hx
  exact Submodule.smul_mem _ (⟨r.1, h r.2⟩ : B) hy

theorem exists_finite_subset_of_subset_integralClosureIdeal {R : Subalgebra vk.integer K} {T G : Set K} (hG : G.Finite) (h : G ⊆ integralClosureIdeal R T) :
    ∃ T0 ⊆ T, T0.Finite ∧ ∀ g ∈ G, ∃ T1 ⊆ T0, g ∈ integralClosureIdeal R T1 := by
  choose! S hS hSf hSc using fun g (hg : g ∈ G) => exists_finite_subset_of_mem_integralClosureIdeal (h hg)
  exact ⟨⋃ g ∈ G, S g, Set.iUnion₂_subset hS, hG.biUnion hSf, fun g hg => ⟨S g, Set.subset_biUnion_of_mem (u := S) hg, hSc g hg⟩⟩

end Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.IntegralClosureIdealFiniteness
