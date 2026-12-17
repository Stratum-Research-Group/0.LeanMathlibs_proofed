import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormRange
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem isFieldOfDefinition_fieldRange {kk : Type u} [Field kk] (g : RankOneBase kk) {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) :
    Desingularization.SemistableReduction.TerminalPresentations.IsFieldOfDefinition g.vE L.incl.fieldRange := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := L.fg
    obtain ⟨s, hs⟩ := L.fin
    refine ⟨t.image L.incl ∪ s.image (algebraMap g.Eb K), le_antisymm ?_ ?_⟩
    · set C : Subfield K := Subfield.closure (algebraMap g.Eb K '' ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.E₀ g.vE : Subfield g.Eb) : Set g.Eb) ∪
        ((t.image L.incl ∪ s.image (algebraMap g.Eb K) : Finset K) : Set K)) with hC
      have hEC : L.E ≤ C.comap (algebraMap g.Eb K) := by
        refine le_of_eq_of_le hs (Subfield.closure_le.mpr ?_)
        rintro x (hx | hx)
        · exact Subfield.subset_closure (Or.inl ⟨x, hx, rfl⟩)
        · exact Subfield.subset_closure (Or.inr (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))))
      let S : IntermediateField L.E L.FormField :=
        { (C.comap L.incl) with
          algebraMap_mem' := fun c => by
            show L.incl (algebraMap L.E L.FormField c) ∈ C
            rw [L.compat]
            exact hEC c.2 }
      have hS : IntermediateField.adjoin L.E (t : Set L.FormField) ≤ S := by
        refine IntermediateField.adjoin_le_iff.mpr fun y hy => ?_
        show L.incl y ∈ C
        exact Subfield.subset_closure (Or.inr (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy))))
      rw [ht] at hS
      intro x hx
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.mp hx
      exact hS (IntermediateField.mem_top : y ∈ (⊤ : IntermediateField L.E L.FormField))
    · refine (Subfield.closure_le).mpr ?_
      rintro x (⟨e, he, rfl⟩ | hx)
      · obtain ⟨y, hy⟩ := L.exists_inclusion_eq_algebraMap_of_mem_subfield e (L.le he)
        exact RingHom.mem_fieldRange.mpr ⟨y, hy⟩
      · rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx | hx
        · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
          exact RingHom.mem_fieldRange.mpr ⟨y, rfl⟩
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨y, hy⟩ := L.exists_inclusion_eq_algebraMap_of_mem_subfield e (hs.ge (Subfield.subset_closure (Or.inr he)))
          exact RingHom.mem_fieldRange.mpr ⟨y, hy⟩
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
    · obtain ⟨y, hy⟩ := L.exists_inclusion_eq_algebraMap_of_mem_subfield (e j) (heE j)
      exact RingHom.mem_fieldRange.mpr ⟨y, hy⟩
    · rw [← he]
      exact Finset.sum_congr rfl fun i _ => by rw [hf, Algebra.smul_def]

end Desingularization.SemistableReduction.LevelIdeals
