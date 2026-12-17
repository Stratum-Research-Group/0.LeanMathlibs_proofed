import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
import Desingularization.LogResolution.FFiniteResolution.GroundChange.NormalizedGroundChange
import Desingularization.LogResolution.FFiniteResolution.GroundChange.FrameDatum
import Desingularization.LogResolution.FFiniteResolution.GroundChange.AmbientBlock
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.StableConvergentModels
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.RegularLocalCharts
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.CorankZeroUniformization
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.SliceTheorem
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialChartUniformization
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdjoinModel
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ChartDenominatorMonomial
import Desingularization.LogResolution.FFiniteResolution.PBasis.NormalizedGroundChange
import Desingularization.LogResolution.ThickLocalUniformization.CompleteAlgClosedAmbient
import Desingularization.LogResolution.FFiniteResolution.GroundChange.PBasisRingEquiv
import Desingularization.LogResolution.FFiniteResolution.GroundChange.TerminalDatumRefinement
import Desingularization.LogResolution.FFiniteResolution.GroundChange.GroundDataGroundField
import Desingularization.LogResolution.FFiniteResolution.GroundChange.FrameEnlargesToDatumZMod
import Desingularization.LogResolution.FFiniteResolution.GroundChange.PolyActOrNextState
import Desingularization.LogResolution.FFiniteResolution.GroundChange.NormalFormExistence
import Desingularization.LogResolution.FFiniteResolution.GroundChange.FinitePairsOfWound
import Desingularization.LogResolution.FFiniteResolution.GroundChange.NotWoundAtEndZMod
import Desingularization.LogResolution.FFiniteResolution.GroundChange.PolynomialActionOfCountable
import Desingularization.LogResolution.FFiniteResolution.GroundChange.DeckTransformPolynomialAction
import Desingularization.LogResolution.FFiniteResolution.GroundChange.TateSpanOfFlagBasis
import Desingularization.LogResolution.FFiniteResolution.GroundChange.FlatDescentLevel
import Desingularization.LogResolution.FFiniteResolution.GroundChange.InvariantDescentLevel
import Desingularization.LogResolution.FFiniteResolution.GroundChange.DeckTransformProperties
import Desingularization.LogResolution.FFiniteResolution.GroundChange.NormalFormEverywhere
import Desingularization.LogResolution.FFiniteResolution.GroundChange.InitialStateExistence
universe u

namespace Desingularization.LogResolution.FFiniteRings.LocalUniformizationToResolution

open Desingularization.LogResolution.FFiniteRings

theorem localUniformizationThickAllDegrees_of_existsRegularChartInClosure
    (hMC : ∀ (p : ℕ) [Fact p.Prime], ThickLocalUniformization.ForAllCompleteAlgClosed.{u} p fun Ω _ _ w => ApproximatingSubalgebraRegularModel.ExistsRegularChartInClosureWithMultiplier p Ω w) :
    ∀ (p : ℕ) [Fact p.Prime], ThickLocalUniformization.LocalUniformizationThickAllDegrees.{u} p :=
  fun p _ => ThickLocalUniformization.localUniformizationThickAllDegrees_of_reduceTrdegOfPosCorank p (ThickLocalUniformization.existsCompleteAlgClosedAmbient p)
      (GroundFieldChange.reduceTrdegOfPosCorank_of_polynomialFamilyExists p
        (GroundFieldChange.polynomialFamilyExists_of_primeFieldHypotheses p (GroundFieldChange.PrimeFieldInstances.existsInitialState_zmod p) (GroundFieldChange.PrimeFieldInstances.hasNormalFormEverywhere_zmod p) (GroundFieldChange.PrimeFieldInstances.normalFormExists_zmod p)
          (GroundFieldChange.PrimeFieldInstances.orthonormalFrameExtension_zmod p) (GroundFieldChange.PrimeFieldInstances.frameEnlargesToDatum_zmod p) (GroundFieldChange.PrimeFieldInstances.finitePairsOfWound_zmod p) (GroundFieldChange.PrimeFieldInstances.existsInvariantDescentLevel_zmod p)
          (GroundFieldChange.PrimeFieldInstances.existsFlatDescentLevel_zmod p) (GroundFieldChange.PrimeFieldInstances.polyActOfCountable_zmod p) (GroundFieldChange.PrimeFieldInstances.deckTransformProperties_zmod p) (GroundFieldChange.PrimeFieldInstances.polyActOfDeckTransforms_zmod p)
          (GroundFieldChange.PrimeFieldInstances.polyActOrNextState_zmod p) (GroundFieldChange.PrimeFieldInstances.notWoundAtEnd_zmod p)))
      (ApproximatingSubalgebraRegularModel.localUniformizationAdjoinTranscendental_of_chartWithMultiplier (fun _ _ _ _ _ _ => ApproximatingSubalgebraRegularModel.localUniformizationOfMonomialCharts) (fun Ω _ _ _ w hw => hMC p Ω w hw)
        (fun Ω _ _ _ w hw => ApproximatingSubalgebraRegularModel.existsChartDenMonomialOfMultiplier_of_isCompleteValuation p Ω w hw)
        (fun Ω _ _ _ w _ => ApproximatingSubalgebraRegularModel.adjoinModelFiniteIntegral Ω w))
      (ApproximatingSubalgebraRegularModel.localUniformizationOfCorankZero p)

end Desingularization.LogResolution.FFiniteRings.LocalUniformizationToResolution
