import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.WindowConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.IdealNormOfStability
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u
theorem supremumWindowOfHypotheses (Λ : Type u) [CommRing Λ] : SupremumWindowOfHypotheses Λ :=
  fun K _ _ _ _ _ _ _ _ Vp _ _ _ F om stab V T hin =>
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.supremumIsIdealNormOfStability Λ K Vp F om stab V T hin.1 hin.2.1 hin.2.2
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
