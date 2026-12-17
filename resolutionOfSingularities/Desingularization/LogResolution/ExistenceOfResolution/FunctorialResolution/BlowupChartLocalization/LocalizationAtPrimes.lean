import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.ChartRingElements
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.NonZeroDivisorPowers
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocusAffine
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.DerivativeIdeal.IdealSheafOrder
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.LocalizationAtPrimes
universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.isLocalization_atPrime_congr {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {p p' : Ideal R}
    [p.IsPrime] [p'.IsPrime] (h : p = p') (hl : IsLocalization.AtPrime S p) :
    IsLocalization.AtPrime S p' := by
  subst h
  exact hl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.LocalizationAtPrimes
