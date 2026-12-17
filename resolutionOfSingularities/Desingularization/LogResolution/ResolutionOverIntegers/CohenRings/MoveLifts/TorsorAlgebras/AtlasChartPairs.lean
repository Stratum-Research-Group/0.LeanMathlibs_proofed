import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.DictionaryWithBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.AtlasInputData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ChartDataOfInput
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.CoordinateSystem
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.RationalModuloPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.IntegralChartsAndProductExtensions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartMixedData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TiltProductData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ReductionModPMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveSections
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltFrameWithMonomialPullback
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.CorrespondenceData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.CongruenceAndNearness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltFrame
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorsorAlgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.LinkedChartProductData
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

namespace ChartPairDictionary

section

variable {kb K : Type u} [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] [Field K] [Algebra kb K] {j : ℕ} {F : TorusVarietyWithBoundary kb K j}

noncomputable def atlasChartPairData (At : TranslatedCoordinateAtlas F) : MixedChartData F :=
  At.toInputData.toData (mixedChartLiftDataCompatible_of_adaptedToChartOfInvariantModT kb (TiltFrameReduction.adaptedToChartOfInvariantModT kb) K F _)

theorem atlasChartPairData_chartAlgebra (At : TranslatedCoordinateAtlas F) (i : At.ι) : (atlasChartPairData At).A i = (At.Y i).A := rfl

theorem atlasChartPairData_firstCoords (At : TranslatedCoordinateAtlas F) (i : At.ι) :
    (atlasChartPairData At).CA i = (⟨At.M, At.E, At.X, (At.Y i).θA, (At.Y i).ω⟩ : MixedCoordinates K At.r) := rfl

theorem atlasChartPairData_secondCoords (At : TranslatedCoordinateAtlas F) (i : At.ι) :
    (atlasChartPairData At).CB i = (⟨At.M, At.E, At.X, (At.Y i).θB, (At.Y i).ω⟩ : MixedCoordinates K At.r) := rfl

end

noncomputable abbrev bundledFrame {kb K : Type u} [Field kb] [Field K] [Algebra kb K] {j : ℕ} (F : TorusVarietyWithBoundary kb K j)
    (c : PresentationChain F F.X) (pp : Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.BoundaryIdealPrincipal F) : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame kb where
  K := K
  j := j
  F := F
  c := c
  pp := pp

end ChartPairDictionary

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
