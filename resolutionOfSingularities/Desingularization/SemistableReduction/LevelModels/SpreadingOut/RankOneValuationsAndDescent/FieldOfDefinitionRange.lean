import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FieldOfDefinitionSeries
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

theorem isFieldOfDefinition_fieldRange_embedding {kk : Type u} [Field kk] (g : ValuedGround kk) {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) :
    Desingularization.SemistableReduction.TerminalPresentations.IsFieldOfDefinition g.vE L.incl.fieldRange := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := L.fg
    refine ⟨t.image L.incl, le_antisymm ?_ ?_⟩
    · set C : Subfield K := Subfield.closure (algebraMap g.Eb K '' ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.E₀ g.vE : Subfield g.Eb) : Set g.Eb) ∪
        ((t.image L.incl : Finset K) : Set K)) with hC
      let S : IntermediateField kk L.formField :=
        { (C.comap L.incl) with
          algebraMap_mem' := fun c => by
            show L.incl (algebraMap kk L.formField c) ∈ C
            rw [L.compat]
            exact Subfield.subset_closure (Or.inl ⟨algebraMap kk g.Eb c, g.E₀.algebraMap_mem c, rfl⟩) }
      have hS : IntermediateField.adjoin kk (t : Set L.formField) ≤ S := by
        refine IntermediateField.adjoin_le_iff.mpr fun y hy => ?_
        show L.incl y ∈ C
        exact Subfield.subset_closure (Or.inr (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)))
      rw [ht] at hS
      intro x hx
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.mp hx
      exact hS (IntermediateField.mem_top : y ∈ (⊤ : IntermediateField kk L.formField))
    · refine (Subfield.closure_le).mpr ?_
      rintro x (⟨e, he, rfl⟩ | hx)
      · obtain ⟨y, hy⟩ := L.base e (L.le he)
        exact RingHom.mem_fieldRange.mpr ⟨y, hy⟩
      · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        exact RingHom.mem_fieldRange.mpr ⟨y, rfl⟩
  · refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨n, c, f, rfl⟩ := L.gen x
    refine sum_mem fun i _ => mul_mem (Subfield.subset_closure (Or.inr ⟨c i, rfl⟩))
      (Subfield.subset_closure (Or.inl (RingHom.mem_fieldRange.mpr ⟨f i, rfl⟩)))
  · intro n x c hx hc hsum
    choose f hf using fun i => RingHom.mem_fieldRange.mp (hx i)
    have h1 : ∑ i, algebraMap g.Eb K (c i) * L.incl (f i) = 0 := by
      rw [← hsum]
      exact Finset.sum_congr rfl fun i _ => by rw [hf, Algebra.smul_def]
    obtain ⟨e, heE, ⟨i, hi⟩, he⟩ := L.ld n f c h1 (Function.ne_iff.mp hc)
    refine ⟨e, fun j => ?_, Function.ne_iff.mpr ⟨i, hi⟩, ?_⟩
    · obtain ⟨y, hy⟩ := L.base (e j) (heE j)
      exact RingHom.mem_fieldRange.mpr ⟨y, hy⟩
    · rw [← he]
      exact Finset.sum_congr rfl fun i _ => by rw [hf, Algebra.smul_def]

end Desingularization.SemistableReduction.LevelSubrings
