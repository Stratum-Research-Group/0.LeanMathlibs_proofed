import Desingularization.SemistableReduction.ValuedFields.Charts.ValuationCenter
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ChartNormalForm

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)
  {n r c s : ℕ} (e : Fin n ≃ Fin r ⊕ Fin c ⊕ Fin s) (τ : Fin n → Ω) (θ x0 : Ω)

theorem generates_field : IntermediateField.adjoin k (Set.range τ ∪ {θ}) = IntermediateField.adjoin k (insert θ (Set.range
    (Sum.elim (fun i => τ (e.symm (Sum.inl i))) (Sum.elim (fun j => τ (e.symm (Sum.inr (Sum.inl j))) - 1)
      (fun l => τ (e.symm (Sum.inr (Sum.inr l)))))))) := by
  apply le_antisymm
  · refine adjoin_le_iff.2 ?_
    rintro x (⟨i, rfl⟩ | hx)
    · obtain ⟨o, rfl⟩ := e.symm.surjective i
      have hm : ∀ o', (Sum.elim (fun i => τ (e.symm (Sum.inl i))) (Sum.elim (fun j => τ (e.symm (Sum.inr (Sum.inl j))) - 1)
          (fun l => τ (e.symm (Sum.inr (Sum.inr l))))) : Fin r ⊕ Fin c ⊕ Fin s → Ω) o' ∈ IntermediateField.adjoin k (insert θ (Set.range
          (Sum.elim (fun i => τ (e.symm (Sum.inl i))) (Sum.elim (fun j => τ (e.symm (Sum.inr (Sum.inl j))) - 1)
          (fun l => τ (e.symm (Sum.inr (Sum.inr l)))))))) :=
        fun o' => subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨o', rfl⟩)
      rcases o with i | j | l
      · exact hm (Sum.inl i)
      · have h1 := add_mem (hm (Sum.inr (Sum.inl j))) (one_mem _)
        simpa using h1
      · exact hm (Sum.inr (Sum.inr l))
    · rw [Set.mem_singleton_iff.1 hx]
      exact subset_adjoin _ _ (Set.mem_insert _ _)
  · refine adjoin_le_iff.2 ?_
    have hm : ∀ i, τ i ∈ IntermediateField.adjoin k (Set.range τ ∪ {θ}) :=
      fun i => subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)
    rintro x (rfl | ⟨o, rfl⟩)
    · exact subset_adjoin _ _ (Or.inr rfl)
    · rcases o with i | j | l
      · exact hm _
      · exact sub_mem (hm _) (one_mem _)
      · exact hm _

theorem generates_ring : Algebra.adjoin (LocalUniformization.valuationRing k w) (insert x0 (Set.range τ)) = Algebra.adjoin (LocalUniformization.valuationRing k w) (insert x0 (Set.range
    (Sum.elim (fun i => τ (e.symm (Sum.inl i))) (Sum.elim (fun j => τ (e.symm (Sum.inr (Sum.inl j))) - 1)
      (fun l => τ (e.symm (Sum.inr (Sum.inr l)))))))) := by
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro x (rfl | ⟨i, rfl⟩)
    · exact Algebra.subset_adjoin (Set.mem_insert _ _)
    · obtain ⟨o, rfl⟩ := e.symm.surjective i
      have hm : ∀ o', (Sum.elim (fun i => τ (e.symm (Sum.inl i))) (Sum.elim (fun j => τ (e.symm (Sum.inr (Sum.inl j))) - 1)
          (fun l => τ (e.symm (Sum.inr (Sum.inr l))))) : Fin r ⊕ Fin c ⊕ Fin s → Ω) o' ∈ Algebra.adjoin (LocalUniformization.valuationRing k w) (insert x0 (Set.range
          (Sum.elim (fun i => τ (e.symm (Sum.inl i))) (Sum.elim (fun j => τ (e.symm (Sum.inr (Sum.inl j))) - 1)
          (fun l => τ (e.symm (Sum.inr (Sum.inr l)))))))) :=
        fun o' => Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨o', rfl⟩)
      rcases o with i | j | l
      · exact hm (Sum.inl i)
      · have h1 := add_mem (hm (Sum.inr (Sum.inl j))) (one_mem _)
        simpa using h1
      · exact hm (Sum.inr (Sum.inr l))
  · refine Algebra.adjoin_le ?_
    have hm : ∀ i, τ i ∈ Algebra.adjoin (LocalUniformization.valuationRing k w) (insert x0 (Set.range τ)) :=
      fun i => Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    rintro x (rfl | ⟨o, rfl⟩)
    · exact Algebra.subset_adjoin (Set.mem_insert _ _)
    · rcases o with i | j | l
      · exact hm _
      · exact sub_mem (hm _) (one_mem _)
      · exact hm _

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ChartNormalForm
