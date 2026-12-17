import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.LogResolutionOfRelativeResolution
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.ValuationChartsOverFFinite
universe u

namespace Desingularization.LogResolution.FFiniteRings.LogResolutionFiniteFrobenius

theorem logResolutionOfFiniteFrobenius_of_thickUniformization (h1 : ∀ (p : ℕ) [Fact p.Prime], Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThickAllDegrees.{u} p)
    (hValuationCharts : ∀ (p : ℕ) [Fact p.Prime], NullAdmissibleCubes.ValuationChartsOverFFiniteOfThickUniformization.{u} p) (hT : NullAdmissibleCubes.ToricRefinementAtValuationsOverFFinite.{u}) (hR : NullAdmissibleCubes.FramesReturnOverFFiniteGround.{u}) :
    FiniteFrobenius.LogResolutionOfFiniteFrobenius.{u} :=
  Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels.logResolutionOfFiniteFrobenius_of_relRes fun k _ _ p _ _ n => NullAdmissibleCubes.relativeEquivalence_of_valuationChartsOverFFinite p (hValuationCharts p) hT hR k (h1 p) n

end Desingularization.LogResolution.FFiniteRings.LogResolutionFiniteFrobenius
