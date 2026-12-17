import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.KunzStrictCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ZariskiChartOfLocalTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LocalTiltExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisOfRegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisSpreadsOut
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ToricChartOfPBasisSpreading
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart

theorem existsStrictChartWithDimension_of_flatPAdicLiftExists {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
    (hFL : ∀ (p : ℕ) [Fact p.Prime], FlatPAdicLiftExists.{u} p) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension Λ :=
  existsStrictChartWithDimension_of_pBasisSpreadsOut hFL (LocalTiltPresentation.localTiltExists Λ) (fun p _ => pBasisOfRegularLocalRing p) (fun p _ => pBasisSpreadsOut p)

theorem existsZariskiChartAt_of_flatPAdicLiftExists {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
    (hFL : ∀ (p : ℕ) [Fact p.Prime], FlatPAdicLiftExists.{u} p) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.ExistsZariskiChartAt Λ :=
  existsZariskiChartAt_of_pBasisSpreadsOut hFL (LocalTiltPresentation.localTiltExists Λ) (fun p _ => pBasisOfRegularLocalRing p) (fun p _ => pBasisSpreadsOut p)

theorem existsZariskiChartWithRegularLogCoords_of_flatPAdicLiftExists {k : Type u} [CommRing k]
    (hFL : ∀ (p : ℕ) [Fact p.Prime], FlatPAdicLiftExists.{u} p) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsZariskiChartWithRegularLogCoordsOfFaithful k :=
  LogChart.existsZariskiChartWithRegularLogCoords_of_localTiltExists hFL (fun _ => LocalTiltPresentation.localTiltExists k) (fun p _ => pBasisOfRegularLocalRing p)
    (fun p _ => pBasisSpreadsOut p)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart
