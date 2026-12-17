import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.Normalization.NormalizationStalkToField
open AlgebraicGeometry CategoryTheory
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr

theorem normalizationStalkRegularDimLeOne : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.{u} := by
  intro hIC p _ k _ _ _ S σ _ _ _ _ E' _ _ _ hreg
  exact ⟨fun t => Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.isRegularLocalRing_stalk_and_krullDim_le_one S E' hIC p k σ hreg t, fun t => (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.stalkToField S E' t).hom,
    fun t => Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.stalkToField_injective S E' t, fun t x => Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.exists_eq_stalkToField_div S E' t x,
    fun t a => congrArg (fun g => g.hom a) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.stalkMap_comp_stalkToField S E' t)⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
