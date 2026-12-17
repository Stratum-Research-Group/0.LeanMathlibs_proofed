import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StratumMonomialExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StratumCompletionInjective
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.MonomialDegreeIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem gaussNormNeZeroOfLocal_of_localizationIsRegular (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] (hR : LocalizationIsRegular p n S)
    (hI : CotangentLinearIndependentOfCoordsMem p n S) (hSI : StratumMapInjective V n S) : GaussNormNeZeroOfLocal V n S :=
  gaussNormNeZeroOfLocal_of_stratumMapInjective V n S (monomialExpansionModuloDivisor V n S hR hI) hSI

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
