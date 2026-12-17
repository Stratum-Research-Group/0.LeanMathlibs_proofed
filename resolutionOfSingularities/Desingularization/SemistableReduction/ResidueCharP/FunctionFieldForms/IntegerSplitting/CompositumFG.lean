import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.Compositum
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.FiniteUniformizedExtension
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

theorem FiniteUniformizedExtensionInField.compositum_fg (L : FiniteUniformizedExtensionInField g B K) (L' : FiniteUniformizedExtension g B) (h : L.E ≤ L'.E) :
    letI := (L.toCompositum L').toAlgebra; ∃ s : Finset (L.compositum L'), IntermediateField.adjoin L'.E (s : Set (L.compositum L')) = ⊤ := by
  letI := (L.toCompositum L').toAlgebra
  classical
  obtain ⟨sK, hK⟩ := L.fg
  set D : Set K := L.incl '' (sK : Set L.FormField) with hDdef
  have hD : D.Finite := sK.finite_toSet.image _
  set T : Set (L.compositum L') := Subtype.val ⁻¹' D with hTdef
  have hT : T.Finite := hD.preimage (Set.injOn_of_injective Subtype.val_injective)
  set C : Subfield K := Subfield.closure (algebraMap g.Eb K '' (L'.E : Set g.Eb) ∪ D) with hC
  have hDF : ∀ x ∈ D, x ∈ L.compositum L' := by
    rintro _ ⟨y, _, rfl⟩
    exact L.inclusion_mem_compositum L' y
  have h1 : ∀ y : L.FormField, L.incl y ∈ C := by
    intro y
    have hle : (IntermediateField.adjoin L.E (sK : Set L.FormField)).toSubfield ≤ C.comap L.incl := by
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.mpr ?_
      rintro _ (⟨c, rfl⟩ | hy)
      · show L.incl (algebraMap L.E L.FormField c) ∈ C
        rw [L.compat c]
        exact Subfield.subset_closure (Or.inl ⟨c, h c.2, rfl⟩)
      · exact Subfield.subset_closure (Or.inr ⟨_, hy, rfl⟩)
    apply hle
    show y ∈ IntermediateField.adjoin L.E (sK : Set L.FormField)
    rw [hK]; trivial
  have hFC : L.compositum L' ≤ C := by
    refine Subfield.closure_le.mpr ?_
    rintro _ (⟨y, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact h1 y
    · exact Subfield.subset_closure (Or.inl ⟨x, hx, rfl⟩)
  refine ⟨hT.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  have hCA : C ≤ (IntermediateField.adjoin L'.E T).toSubfield.map (L.compositum L').subtype := by
    refine Subfield.closure_le.mpr ?_
    rintro _ (⟨c, hc, rfl⟩ | hx)
    · exact ⟨algebraMap L'.E (L.compositum L') ⟨c, hc⟩, IntermediateField.algebraMap_mem _ _, rfl⟩
    · exact ⟨⟨_, hDF _ hx⟩, IntermediateField.subset_adjoin _ _ hx, rfl⟩
  refine eq_top_iff.mpr fun z _ => ?_
  obtain ⟨y, hy, hyz⟩ := hCA (hFC z.2)
  have : y = z := Subtype.ext hyz
  rw [← this]; exact hy

end Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
