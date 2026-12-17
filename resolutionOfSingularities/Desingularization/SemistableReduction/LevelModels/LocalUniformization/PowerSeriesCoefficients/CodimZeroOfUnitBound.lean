import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.MonomialValuationBound
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem codimZero_of_unitBound_of_gauss (hMonomialMemIntegralClosure : MonomialMemIntegralClosure vk) (hEU : StrictlyStableIdealExtends vk) (hCL : ChainLiftsToBlowup vk) (hStabilityProperties : StabilityProperties vk)
    (hLL : LogBlowupPreservesLocalStructure vk) (hGO : GoodLocusIsOpen vk) (hMM : LogDerivativeClosureMonomial vk) (hMS : MonomialIdealTaylorBounded vk) (hB : CommutativeAlgebra.SpecLocalizationProperties vk)
    (hV : CommutativeAlgebra.VarietyProperties vk) (hI : CommutativeAlgebra.IdealSheafProperties vk) (hNormalizedBlowupProperties : CommutativeAlgebra.NormalizedBlowupProperties vk) (hM : CommutativeAlgebra.ModelProperties vk) (hPt : CommutativeAlgebra.ValuationPointProperties vk)
    (hG : GaussNormProperties vk) : StableIdealsRelatedOfCodimZero vk := by
  have hBound := monomialValuationBound_of_monomialMemIntegralClosure vk hMonomialMemIntegralClosure hEU hCL hStabilityProperties hLL hGO hB hV hI hNormalizedBlowupProperties hM hPt hG
  exact CodimZeroMonomialBound.codimZero_of_monomialBound vk hBound hGO hM.pullbackIdealQuasiCoherent hMM hMS

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
