import Desingularization.FunctorialResolution.ValuativeIdealOverlaps.PointExtension
import Desingularization.FunctorialResolution.ValuativeIdealBounds.AttainmentOnGeneratorCharts
import Desingularization.FunctorialResolution.ValuativeIdealBounds.NonZeroDivisorsAndSpans
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.ValuativeIdealBounds

lemma isUnit_of_mem_nonZeroDivisors_of_isLocalization {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K]
    {x : K} (hx : x ∈ nonZeroDivisors K) : IsUnit x := by
  have hx' : x ∈ IsUnit.submonoid K := IsFractionRing.nonZeroDivisors_eq_isUnit A K ▸ hx
  exact (IsUnit.mem_submonoid_iff x).mp hx'

end Desingularization.FunctorialResolution.ValuativeIdealBounds
