import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LevelFieldAdjoin
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
variable {kk : Type u} [Field kk]
theorem levelFieldAdjoin_fg {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : DiscreteSubfield g) {n : ℕ} (x : Fin n → K) :
    letI := (levelFieldAdjoinMap L x).toAlgebra; ∃ s : Finset (levelFieldAdjoin L x), IntermediateField.adjoin L.E (s : Set (levelFieldAdjoin L x)) = ⊤ := by
  letI := (levelFieldAdjoinMap L x).toAlgebra
  classical
  set D : Set K := Set.range x with hDdef
  have hD : D.Finite := Set.finite_range x
  set T : Set (levelFieldAdjoin L x) := Subtype.val ⁻¹' D with hTdef
  have hT : T.Finite := hD.preimage (Set.injOn_of_injective Subtype.val_injective)
  have hDF : ∀ z ∈ D, z ∈ levelFieldAdjoin L x := by
    rintro _ ⟨i, rfl⟩
    exact Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
  refine ⟨hT.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  have hCA : levelFieldAdjoin L x ≤ (IntermediateField.adjoin L.E T).toSubfield.map (levelFieldAdjoin L x).subtype := by
    refine Subfield.closure_le.mpr ?_
    rintro _ (⟨c, hc, rfl⟩ | hz)
    · exact ⟨algebraMap L.E (levelFieldAdjoin L x) ⟨c, hc⟩, IntermediateField.algebraMap_mem _ _, rfl⟩
    · exact ⟨⟨_, hDF _ hz⟩, IntermediateField.subset_adjoin _ _ hz, rfl⟩
  refine eq_top_iff.mpr fun z _ => ?_
  obtain ⟨y, hy, hyz⟩ := hCA z.2
  have hyz' : y = z := Subtype.ext hyz
  rw [← hyz']
  exact hy
end Desingularization.SemistableReduction.LevelIdeals
