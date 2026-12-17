import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.AdjoinRangeSubfield
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.FiniteUniformizedExtension
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
variable {kk : Type u} [Field kk]
theorem adjoinRangeSubfield_fg {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K] (L : FiniteUniformizedExtension g B) {n : ℕ} (x : Fin n → K) :
    letI := (toAdjoinRangeSubfield L x).toAlgebra; ∃ s : Finset (adjoinRangeSubfield L x), IntermediateField.adjoin L.E (s : Set (adjoinRangeSubfield L x)) = ⊤ := by
  letI := (toAdjoinRangeSubfield L x).toAlgebra
  classical
  set D : Set K := Set.range x with hDdef
  have hD : D.Finite := Set.finite_range x
  set T : Set (adjoinRangeSubfield L x) := Subtype.val ⁻¹' D with hTdef
  have hT : T.Finite := hD.preimage (Set.injOn_of_injective Subtype.val_injective)
  have hDF : ∀ z ∈ D, z ∈ adjoinRangeSubfield L x := by
    rintro _ ⟨i, rfl⟩
    exact Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
  refine ⟨hT.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  have hCA : adjoinRangeSubfield L x ≤ (IntermediateField.adjoin L.E T).toSubfield.map (adjoinRangeSubfield L x).subtype := by
    refine Subfield.closure_le.mpr ?_
    rintro _ (⟨c, hc, rfl⟩ | hz)
    · exact ⟨algebraMap L.E (adjoinRangeSubfield L x) ⟨c, hc⟩, IntermediateField.algebraMap_mem _ _, rfl⟩
    · exact ⟨⟨_, hDF _ hz⟩, IntermediateField.subset_adjoin _ _ hz, rfl⟩
  refine eq_top_iff.mpr fun z _ => ?_
  obtain ⟨y, hy, hyz⟩ := hCA z.2
  have hyz' : y = z := Subtype.ext hyz
  rw [← hyz']
  exact hy
end Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
