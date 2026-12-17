import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.ChartAxioms.LogChartStructure
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.AlgClosedPositiveCharacteristicGrounds
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ChartAlgebraHypotheses
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.TaylorStableMonomial
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.CloseUpSpan
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.TranslationFieldOfDefinition
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.CoefficientVectors
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.Contraction
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.CoeffStableSubfield
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.JacobianParameters
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ResidueMapFieldOfDefinition
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.HorizontalClosureValuation
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.CutAlgClosed
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.SemistableCoordinatesOffBoundary
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.JacobianCut
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableChartTheorem.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.PolytopeMonoid.GordanLemma
import Desingularization.SemistableReduction.LevelModels.PolytopeMonoid.GeneratorSaturation
import Desingularization.SemistableReduction.LevelModels.PolytopeMonoid.MonomialTermValuation
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem algebraFamilyMonoidHypotheses_of_localUniformization (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) :
    Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AlgebraFamilyMonoidHypotheses g.vE where
  alg := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.chartAlgebraHypotheses_of_posCharLocalUniformization hR p kk g
  fam := { extLev := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.extensionMapsFieldOfDefinitionToPowerSeries g.vE, transLev := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.translationMapsFieldOfDefinitionToPowerSeries_valuation g, coefFGComb := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coeffVectorsFiniteSpanOfCommonLevel_valuation g, contrFG := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.contractionFinitelyGenerated_valuation g }
  cuFG := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.closeUpSpanFG_valuation g
  m1 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.polytopeMonoidFinitelyGenerated
  m2 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.saturationOfGeneratorsIsPolytopeMonoid
  faceCutOutByVertices := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.faceCutOutByVertices
  exists_jacobian_parameters_at_prime_over_integers := Desingularization.SemistableReduction.LevelSubrings.existsJacobianParametersAtPrimeOverIntegers_valuedGround g
  taylorStableIdealEqSpan := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.taylorStableIdealEqSpanTerms_valuedGround p g
  levEx := fun hK => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_isFieldOfDefinition_of_essFiniteType g hK

theorem semistableCoordinateHypotheses_of_localUniformization (_hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) :
    Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.SemistableCoordinateHypotheses g.vE where
  isCoherent_closure_of_horizontal := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isCoherentClosureOfHorizontal_valuation g
  nrm := ⟨g.π, g.nrm⟩
  cutBasicO := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.cutProperty_of_isAlgClosed p kk g
  resLev := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.residueMapPreservesLargeFieldOfDefinition_valuation g
  semistable_coordinates_properties_off_boundary := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.semistableCoordinatesPropertiesOffBoundary_valuation p kk g
  jacCut := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.jacobianCut_of_isAlgClosed p kk g

theorem StandingHypotheses.valuation_specLocalization_of_localUniformization (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.satisfies_specLocalization g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.varietyProperties (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.varietyProperties g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.idealSheafProperties (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties g.vE := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.idealSheafProperties g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.normalizedBlowupProperties (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties g.vE := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.normalizedBlowupProperties g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.normalizedBlowupUniversalProperty (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupUniversalProperty g.vE := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.normalizedBlowupUniversalProperty g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.modelProperties (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties g.vE := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.modelProperties g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.valuationPointProperties (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ValuationPointProperties g.vE := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.valuationPointProperties g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.tubeTopology (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.TubeTopology g.vE := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.tubeTopology g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.integralClosureOfIdealProperties (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties g.vE := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.integralClosureOfIdealProperties g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.goodLocusIsOpen (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.GoodLocusIsOpen g.vE := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.goodLocusIsOpen g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.pointsOfLogChartGood (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.PointsOfLogChartGood (vk := g.vE) := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.pointsOfLogChartGood g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.chartExponentMemUnitFaceGroup (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.ChartExponentMemUnitFaceGroup (vk := g.vE) := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.chartExponentMemUnitFaceGroup g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.exponentEqZeroOfIsUnitTerm (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.ExponentEqZeroOfIsUnitTerm (vk := g.vE) := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.exponentEqZeroOfIsUnitTerm g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.semistableIffSimplexMonoid (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.SemistableIffSimplexMonoid (vk := g.vE) := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.semistableIffSimplexMonoid g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.chainProperties (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainProperties g.vE := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.chainProperties g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.coeffPreservationProperties (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffPreservationProperties g.vE := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.coeffPreservationProperties g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.torusPresentationProperties (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties g.vE := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.torusActionProperties g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.strictlyStableIdealExtends (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.StrictlyStableIdealExtends g.vE := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.strictlyStableIdealExtends g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.stableUnderIdealOperations (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.StableUnderIdealOperations g.vE := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.stable_under_idealOperations g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.standingHypotheses (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.StandingHypotheses g.vE := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.standingHypotheses g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.existsLocalization (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsLocalization g.vE := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.exists_localization g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.localizationProperties (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizationProperties g.vE := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.localizationProperties g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.standardTowerProperties (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AlgebraicLemmas g.vE := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.standardProperties g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.logTaylorCalculus (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogTaylorCalculus g.vE := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.logTaylorCalculus g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.principalizationRelationProperties (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.PrincipalizationRelationProperties g.vE := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.principalizationRelationProperties g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.existsMonomialBlowupOnGoodLocus (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsMonomialBlowupOnGoodLocus g.vE := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.exists_monomialBlowup_on_goodLocus g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.goodAndSemistableLociOpen (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.GoodAndSemistableLociOpen g.vE := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.goodLocus_and_semistableLocus_isOpen g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.strictlyStablePropertiesCoherentRadicalClosure (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.StrictlyStablePropertiesCoherentRadicalClosure g.vE := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.strictlyStableProperties_coherentRadicalClosure g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.localizationPreservesStructure (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.LocalizationPreservesStructure g.vE := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.localization_preserves_structure g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.stableIdealOnModelDescends (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.StableIdealOnModelDescends g.vE := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.stableIdeal_on_model_descends g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.extendStableIdealFromOpen (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExtendStableIdealFromOpen g.vE := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.extend_stableIdeal_from_open g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.existsSingularLocusIdeal (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsSingularLocusIdeal g.vE := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.exists_singularLocusIdeal g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.semistableCoordinateHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.existsGaussPointInClass (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsGaussPointInClass g.vE := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.exists_gaussPoint_in_class g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.existsRestrictedFrameWithBoundaryImage (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsRestrictedFrameWithBoundaryImage g.vE := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.exists_restrictedFrame_with_boundaryImage g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.semistableCoordinateHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.restrictedFrameTypeDropsOfCoherent (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.RestrictedFrameTypeDropsOfCoherent g.vE := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.restrictedFrameType_drops_of_coherent g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.semistableCoordinateHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.minorsIdealStable (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.MinorsIdealStable g.vE := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.minorsIdeal_stable g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.semistableCoordinateHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.cutConsequencesOfHorizontal (_hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.CutConsequencesOfHorizontal g.vE := fun p _ kk _ _ _ g => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.cutProperty_of_isAlgClosed p kk g

theorem StandingHypotheses.jacobianCriterionOffBoundary (_hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.JacobianCriterionOffBoundary g.vE := fun p _ kk _ _ _ g => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.jacobianCut_of_isAlgClosed p kk g

theorem StandingHypotheses.coeffSpanProperties (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties g.vE := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.seriesExpansionExists g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.logSubmersiveTaylorSubstitution (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveTaylorSubstitution g.vE := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.submonoidTaylorExpansion g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g)

theorem StandingHypotheses.taylorMapExistsUnique (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallAlgClosedPosCharGround.{u} fun _ _ _ g _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TaylorMapExistsUnique g.vE := fun p _ kk _ _ _ g =>
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableModels.LogBlowupProperties.taylorMapExistsUnique g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraFamilyMonoidHypotheses_of_localUniformization hR p kk g)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
