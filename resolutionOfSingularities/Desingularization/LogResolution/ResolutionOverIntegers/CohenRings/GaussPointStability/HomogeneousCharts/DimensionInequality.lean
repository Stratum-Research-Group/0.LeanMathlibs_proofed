import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.DimensionInequality
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

theorem krullDimLocalizationLeTrdegAdd_of_dimensionInequality (k : Type u) [CommRing k] [IsLocalRing k] (hS : DimensionInequality k) : KrullDimLocalizationLeTrdegAdd k := by
  intro p _ κ _ _ red ee m sb t ph hW _hp K _ _ _ A mx hA hm _hpm
  exact hS p κ red ee m sb t ph hW K A mx hm.isPrime hA.1 hA.2.1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
