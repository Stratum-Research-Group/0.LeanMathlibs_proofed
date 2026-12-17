import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.OpenMoveCharacterizationOfTorusMove
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.PolynomialExtensionOfTubeChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.PointOfBasicOpen
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.BasicOpenPointReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.CenteredLiftOfNearPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.TubePointAdjustedCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.OpenTorusMoveOfTwistedLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.TwistedLiftPredicates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.TwistedTubePointOfPolynomialExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.TwistOpenMove
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.TubeTorus
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.PointOverChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.TwistedLiftOfOpenMove
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.ChartResidueMapGraded
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.openMoveCharacterization_of_chartResidueMapIsGraded {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (hLiesOverIffCompatReduction : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LiesOverIffHasCompatibleReduction Vp Λ kb) (hEx : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ExistsPointOverOnChart Vp Λ kb) (hUp : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ExistsCentredLiftInCharts Vp Λ kb)
    (hPT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ExistsOpenMovePointOnLinkedChart Vp Λ kb) (hChartResidueMapIsGraded : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartResidueMapIsGraded Vp Λ kb) (hML : OpenMoves.ExistsTwistedLiftOfOpenMove Vp Λ kb) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.OpenMoveCharacterizationOnLinkedChartProductData Vp Λ kb :=
  openMoveCharacterization_of_openTorusMove Vp Λ kb hLiesOverIffCompatReduction hEx hUp hPT (existsPolynomialExtensionOfTubeChart Vp Λ kb) (existsPointOfBasicOpen Vp) (reductionEq_of_isPointOfBasicOpen Vp Λ kb) (existsCentredLiftOfNearPoint Vp Λ kb)
    (existsTubePointWithAdjustedCoordinates_of_torusTranslate Vp Λ kb (tubeTorusClosed Vp Λ kb))
    (existsOpenTorusMoveOverOpenMove_of_twistedLift Vp Λ kb hML
      (existsTwistedTubePoint_of_existsPolynomialExtension Vp Λ kb hLiesOverIffCompatReduction (existsTwist Vp Λ kb) (twistIsOpenMove Vp Λ kb) hChartResidueMapIsGraded (existsPolynomialExtensionOfTubeChart Vp Λ kb)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.openMoveCharacterization_of_liesOverIff_of_twistedLift {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (hLiesOverIffCompatReduction : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LiesOverIffHasCompatibleReduction Vp Λ kb) (hML : OpenMoves.ExistsTwistedLiftOfOpenMove Vp Λ kb) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.OpenMoveCharacterizationOnLinkedChartProductData Vp Λ kb :=
  openMoveCharacterization_of_chartResidueMapIsGraded Vp Λ kb hLiesOverIffCompatReduction (existsPointOverOnChart Vp Λ kb) (UntiltPointCenter.untiltPointCenter Vp Λ kb) (existsOpenMovePointOnLinkedChart Vp Λ kb)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.chartResidueMapIsGraded Vp Λ kb) hML

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.openMoveCharacterization_of_liesOverIff {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (hLiesOverIffCompatReduction : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LiesOverIffHasCompatibleReduction Vp Λ kb) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.OpenMoveCharacterizationOnLinkedChartProductData Vp Λ kb :=
  openMoveCharacterization_of_liesOverIff_of_twistedLift Vp Λ kb hLiesOverIffCompatReduction (existsTwistedLiftOfOpenMove Vp Λ kb)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts
