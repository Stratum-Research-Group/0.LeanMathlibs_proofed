import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussPointExistence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussPointProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem gaussPointProperties_of_goodnessDescends (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hA : CoeffSpanProperties vk) (hG : GaussNormProperties vk) (hC : ChainProperties vk) (hP : ValuationPointProperties vk)
    (hM : ModelProperties vk) (hN : NormalizedBlowupProperties vk) (hId : IdealSheafProperties vk) (hIc : IntegralClosureOfIdealProperties vk) (hKp : CoeffPreservationProperties vk) (hKr : KrullDomainProperty vk) (hS : StabilityProperties vk)
    (hGD : GoodnessDescendsFromGenericTranslate vk) (hT : TorusPresentationProperties vk) : GaussPointProperties vk :=
  { gen := GaussPointDescent.forall_isGenericTranslate_normalizedBlowup vk hB hV hA hG hC hP hM hN
    gen0 := GaussNorms.gaussPoint_eq_gaussNorm_and_isGenericTranslate vk hA hC hG hB hV hP hM
    inv := GaussNorms.isInvariantPoint_of_isGaussPoint vk hA hC hG hB hV hP hM
    gaussPointOfAdmissibleBlowup := GaussPointDescent.forall_isGaussPoint_properties_descend vk hB hV hA hG hC hP hM hId hIc hKp hKr hS hGD
    same := GaussPointDescent.forall_isGaussPoint_iff_of_samePresentations vk hB hV hA hG hC hP hM hId hT (existsUniqueGaussPoint vk hA hC hG hB hV hP hM hId hIc hS) }

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
