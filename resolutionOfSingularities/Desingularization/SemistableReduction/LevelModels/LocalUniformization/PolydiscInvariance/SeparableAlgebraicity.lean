import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.EtaleLocallyMonogenic
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem separableAlgebraicityOfWords (hB : SpecLocalizationProperties vk) (hES : EtaleSeriesHaveCoeffsInFieldOfDefinition vk) : SeparableAlgebraicityOfWords vk where
  car := by
    intro K _ _ σ τ R S _ hS hM hC
    exact SeparableAlgebraicityOfWords.isSeparableAlgebraic_of_isInHenselization τ hS hM hC
  word := by
    intro K _ _ l h
    exact SeparableAlgebraicityOfWords.isSeparableAlgebraic_expansionOfList l h
  car_mono := by
    intro K _ _ σ τ R R' S hD hC
    exact SeparableAlgebraicityOfWords.isInHenselization_of_dominates τ hD hC
  car_ext := by
    intro K _ _ K' _ _ σ ι _ i v τ τ' R S R' hE hR' hD hv hC hV
    exact SeparableAlgebraicityOfWords.isInHenselization_adjoin_of_isExtensionFixing i v τ τ' hR' hE hD hv hC hV
  ofAlg := by
    intro K _ _ p A R hA hp hR hT
    exact SeparableAlgebraicityOfWords.exists_isInHenselization_of_isAlgebraicOn hB SeparableAlgebraicityOfWords.EtaleLocalMonogenic.etaleDomainLocallyMonogenic hES p A R hA hp hR hT

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
