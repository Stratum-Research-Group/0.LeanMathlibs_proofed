import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.NormalizedBlowupSeparatedModification
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.VarietyProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem normalizedBlowupProperties (hb : SpecLocalizationProperties vk) (hg : GradedSubalgebraProperties vk) (hi : IdealSheafProperties vk) (hnf : NormalizationFinite vk) (hni : NormalizationGradingInvariant vk) : NormalizedBlowupProperties vk :=
  have hv : VarietyProperties vk := varietyProperties vk hb hg
  { blc_chart := fun hA hS => isAffineChart_and_isHomogeneous_normalizedBlowupChart hnf hni hg hA hS
    charts := fun hW hA hS => mem_normalizedBlowup_le_iff_of_isGeneratedOn hb hv hW hA hS
    at_pt := fun hW hJ hR hS => mem_normalizedBlowup_le_iff_of_eq_span hb hv hi hW hJ hR hS
    var := fun hW hJ => isSeparatedVariety_and_isModification_normalizedBlowup hb hv hi hnf hni hg hW hJ
    up := fun hW hJ hR hS hn hd hp => exists_dominated_mem_normalizedBlowup_of_span_singleton hb hv hi hW hJ hR hS hn hd hp
    of_princ := fun hW hJ hR => mem_normalizedBlowup_iff_isPrincipalAt hb hv hi hW hJ hR
    res := fun hW hJ hV => (normalizedBlowup_of_isOpenSubspace hb hv hnf hni hg hW hJ hV)
    congr := fun h => normalizedBlowup_eq_of_forall_mem_eq h }

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
