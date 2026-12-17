import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.SpanInNormalization
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K''] [FaithfulSMul k K'']

def weightIdealProduct (T : K'') (L : List ℕ) : IdealSheaf k K'' :=
  L.foldr (fun l J => idealMul (weightIdeal (K' := K') T l) J) (fun R => spanIn R {1})

theorem weightIdealRangeProduct_eq_weightIdealProduct_range (T : K'') (r : ℕ) : (weightIdealRangeProduct (K' := K') T r : IdealSheaf k K'') = weightIdealProduct (K' := K') T (List.range r) := rfl

theorem weightIdealProduct_cons (T : K'') (l : ℕ) (L : List ℕ) (R : Subalgebra k K'') :
    weightIdealProduct (K' := K') T (l :: L) R =
      spanIn R {f | ∃ a ∈ weightIdeal (K' := K') T l R, ∃ b ∈ weightIdealProduct (K' := K') T L R, f = a * b} := rfl

theorem div_prod_mem_of_mem_weightIdealProduct {T : K''} {R R₃ : Subalgebra k K''} (h : R ≤ R₃) (c : ℕ → K'') : ∀ L : List ℕ,
    (∀ l ∈ L, ∀ a ∈ weightIdeal (K' := K') T l R, a / c l ∈ R₃) → ∀ x ∈ weightIdealProduct (K' := K') T L R, x / (L.map c).prod ∈ R₃
  | [], _ => by
      intro x hx
      rw [List.map_nil, List.prod_nil, div_one]
      exact spanIn_subset_of_le h (Set.singleton_subset_iff.2 R₃.one_mem) hx
  | l :: L, hc => by
      intro x hx
      rw [weightIdealProduct_cons] at hx
      rw [List.map_cons, List.prod_cons]
      refine div_mem_of_mem_spanIn h ?_ x hx
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [← div_mul_div_comm]
      exact R₃.mul_mem (hc l (by simp) a ha) (div_prod_mem_of_mem_weightIdealProduct h c L (fun l' hl' => hc l' (by simp [hl'])) b hb)

theorem prod_mem_weightIdealProduct {T : K''} {R : Subalgebra k K''} (c : ℕ → K'') : ∀ L : List ℕ,
    (∀ l ∈ L, c l ∈ weightIdeal (K' := K') T l R) → (L.map c).prod ∈ weightIdealProduct (K' := K') T L R
  | [], _ => by
      rw [List.map_nil, List.prod_nil]
      exact Submodule.subset_span rfl
  | l :: L, hc => by
      rw [weightIdealProduct_cons, List.map_cons, List.prod_cons]
      exact Submodule.subset_span ⟨c l, hc l (by simp), _, prod_mem_weightIdealProduct c L (fun l' hl' => hc l' (by simp [hl'])), rfl⟩

theorem span_weightIdealProduct_cons {T : K''} {R R'' : Subalgebra k K''} (h : R ≤ R'') (l : ℕ) (L : List ℕ) :
    Submodule.span R'' (weightIdealProduct (K' := K') T (l :: L) R) =
      Submodule.span R'' (weightIdeal (K' := K') T l R) * Submodule.span R'' (weightIdealProduct (K' := K') T L R) := by
  rw [weightIdealProduct_cons, span_spanIn h, Submodule.span_mul_span]
  congr 1
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

theorem exists_span_weightIdealProduct_eq_span_weightIdeal_mul {T : K''} {R R'' : Subalgebra k K''} (h : R ≤ R'') : ∀ (L : List ℕ) (l : ℕ), l ∈ L →
    ∃ J : Submodule R'' K'', Submodule.span R'' (weightIdealProduct (K' := K') T L R) =
      Submodule.span R'' (weightIdeal (K' := K') T l R) * J
  | [], l, hl => by simp at hl
  | l' :: L, l, hl => by
      rw [span_weightIdealProduct_cons h]
      rcases List.mem_cons.1 hl with rfl | hl
      · exact ⟨_, rfl⟩
      · obtain ⟨J, hJ⟩ := exists_span_weightIdealProduct_eq_span_weightIdeal_mul h L l hl
        exact ⟨Submodule.span R'' (weightIdeal (K' := K') T l' R) * J, by rw [hJ, mul_left_comm]⟩

theorem list_prod_map_range (c : ℕ → K'') (n : ℕ) : ((List.range n).map c).prod = ∏ i ∈ Finset.range n, c i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]; simp

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct
