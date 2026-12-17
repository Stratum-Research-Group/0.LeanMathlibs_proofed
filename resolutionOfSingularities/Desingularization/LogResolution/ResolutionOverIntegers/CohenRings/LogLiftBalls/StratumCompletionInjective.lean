import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LocalizedStratumCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StratumMapInjectivity
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.localRingToCompletionInjective_of_stratumMapInjective (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] (hM : MonomialExpansionModuloDivisor V n S)
    (hSI : StratumMapInjective V n S) : LocalRingToCompletionInjective V n S :=
  localRingToCompletionInjective_of_stratumMapWellDefinedInjective V n S hM (stratumMapWellDefinedInjective_of_stratumMapInjective V n S hSI)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.gaussNormNeZeroOfLocal_of_stratumMapInjective (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] (hM : MonomialExpansionModuloDivisor V n S)
    (hSI : StratumMapInjective V n S) : GaussNormNeZeroOfLocal V n S :=
  gaussNormNeZeroOfLocal_of_localRingToCompletionInjective V n S (localRingToCompletionInjective_of_stratumMapInjective V n S hM hSI)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
