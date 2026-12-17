import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.KrullDomainAndNormSphere
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
universe u

variable (k : Type u) [CommRing k]

def IsRegularLocalRingOfSnc : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf k K) (R : Subalgebra k K),
  IsChartPoint R → IsSncAt π R → IsRegularLocalRing R

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
