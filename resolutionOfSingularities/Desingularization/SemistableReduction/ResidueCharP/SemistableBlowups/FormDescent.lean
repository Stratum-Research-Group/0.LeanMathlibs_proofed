import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.SemistableReductionImplications
import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.OffBoundaryConsequences
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.SemistableCoordinateHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationFromCoherence
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NormalizationFinite
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.NonunitNormBound
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.FreeParameterPrime
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersOverIntegers
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FiniteLevelMoves
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.CoeffStableSubfield
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ChartMinimalPrimes
import Desingularization.SemistableReduction.LevelModels.PolytopeMonoid.GordanLemma
import Desingularization.SemistableReduction.LevelModels.PolytopeMonoid.GeneratorSaturation
import Desingularization.SemistableReduction.LevelModels.PolytopeMonoid.MonomialTermValuation
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

structure FormDescentProperties {kk : Type u} [Field kk] (g : RankOneBase kk) : Prop where
  coh : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsCoherentAtChartsAndPoints g.vE
  complementOfOpenIsZeroLocus : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ComplementOfOpenIsZeroLocus g.vE
  coefFG : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.CoeffSpanFGOfFiniteLevel g.vE
  etRelLev : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.EtaleFlatnessRelationOfFiniteLevel g.vE
  kr : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalizationHeightLeOneIsRankOne g.vE
  pit : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.PrincipalIdealTheoremAtPoint g.vE
  ht1Inter : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.PointEqInterHeightOneLocalizations g.vE
  domRk1 : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.DominatedByRankOneValuation g.vE
  dimV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.DimensionFormulaVerticalPoint g.vE
  transLev : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TranslationMapsFieldOfDefinitionToPowerSeries g.vE
  coefFGComb : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.CoeffVectorsFiniteSpanOfCommonLevel g.vE
  contrFG : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate.ContractionFinitelyGenerated g.vE
  cuFG : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.CloseUpSpanFG g.vE
  mLocal : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TaylorStableIdealEqSpanTerms g.vE
  levEx : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsFieldOfDefinition g.vE
  closure_horizontal : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsCoherentClosureOfHorizontal g.vE
  resLev : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ResidueMapPreservesLargeFieldOfDefinition g.vE
  contrFGle : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ContractionFGOfConstantMem g.vE
  etale_series_of_form : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.EtaleSeriesHaveCoeffsInFieldOfDefinition g.vE
  mBd : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormBoundOfNonunitsAtLocalization g.vE
  yPrime : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.FreeParameterPrime g.vE

theorem chartGood_of_isAlgClosed {kk : Type u} [Field kk] [IsAlgClosed kk] (g : RankOneBase kk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters.ExistsJacobianParametersAtPrimeOverIntegers g.vE :=
  Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.existsJacobianParametersAtPrimeOverIntegers_of_perfect g.Eb kk g.ρ g.ρ_surj g.ρ_ker

theorem algebraFamilyMonoidHypotheses_of_isAlgClosed {kk : Type u} [Field kk] [IsAlgClosed kk] (g : RankOneBase kk) (rft : Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE) (h : FormDescentProperties g) : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AlgebraFamilyMonoidHypotheses g.vE where
  alg := { coh := h.coh, complementOfOpenIsZeroLocus := h.complementOfOpenIsZeroLocus, coefFG := h.coefFG, move_finite_level := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.moveOfLevelMapsToFiniteLevel_of_discretelyValuedBase g.vE, etRelLev := h.etRelLev, normFin := Desingularization.SemistableReduction.LevelSubrings.normalizationFinite_of_normalizationIsFG g.vE rft, kr := h.kr,
           minimalPrimes_finite := Desingularization.SemistableReduction.LevelSubrings.chartMinimalPrimesSpanFinite_of_discretelyValuedBaseSubfield g.vE, pit := h.pit, ht1Inter := h.ht1Inter, domRk1 := h.domRk1, dimV := h.dimV }
  fam := { extLev := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.extensionMapsFieldOfDefinitionToPowerSeries g.vE, transLev := h.transLev, coefFGComb := h.coefFGComb, contrFG := h.contrFG }
  cuFG := h.cuFG
  m1 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.polytopeMonoidFinitelyGenerated
  m2 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.saturationOfGeneratorsIsPolytopeMonoid
  faceCutOutByVertices := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.faceCutOutByVertices
  exists_jacobian_parameters_at_prime_over_integers := chartGood_of_isAlgClosed g
  taylorStableIdealEqSpan := h.mLocal
  levEx := h.levEx

theorem semistableCoordinateHypotheses_of_level {kk : Type u} [Field kk] (g : RankOneBase kk) (h : FormDescentProperties g) : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.SemistableCoordinateHypotheses g.vE :=
  have hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.specLocalizationProperties_of_isCoherentAtChartsAndPoints g.Eb h.coh
  { isCoherent_closure_of_horizontal := h.closure_horizontal, nrm := ⟨g.π, g.nrm⟩, cutBasicO := cutConsequencesOfHorizontal_of_specLocalization g hB, resLev := h.resLev, semistable_coordinates_properties_off_boundary := semistableCoordinatesPropertiesOffBoundary_of_specLocalization g hB, jacCut := jacobianCriterionOffBoundary_of_specLocalization g hB }

def HasFormDescentProperties : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk) [CharZero g.Eb], Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → FormDescentProperties g

end Desingularization.SemistableReduction.LevelIdeals
