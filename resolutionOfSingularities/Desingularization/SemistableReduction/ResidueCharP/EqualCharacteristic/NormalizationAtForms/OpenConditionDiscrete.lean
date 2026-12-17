import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.DiscreteLevelProperties
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.DiscreteBaseNoetherian
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.CoherenceAtChartsAndPoints
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.ComplementOfOpenZeroLocus
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.CoefficientSpanFiniteness
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.CloseUpSpanFiniteness
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.FieldOfDefinitionExistence
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.EtaleFlatnessRelation
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullPropertiesAtPoints
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.VerticalDimensionFormula
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.SpecialFiberDimensionFormula
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ChartMinimalPrimes
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FiniteLevelMoves
import Desingularization.SemistableReduction.LevelModels.PolytopeMonoid.GordanLemma
import Desingularization.SemistableReduction.LevelModels.PolytopeMonoid.MonomialTermValuation
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem valuedFieldFoundations_of_polynomialCoordinates {kk : Type u} [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) (L : DiscreteSubfieldOver g B)
    (hK : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart.VerticalCoordinates.PolynomialCoordinatesAtVerticalPrimes L.valuation) (hM : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TaylorStableIdealEqSpanTerms L.valuation) : ValuedFieldAxioms.ValuedFieldFoundations L.valuation where
  alg :=
    { coh := isCoherentAtChartsAndPoints_atAllLevels kk g B L
      complementOfOpenIsZeroLocus := complementOfOpenIsZeroLocus_atAllLevels kk g B L
      coefFG := coeffSpanFGOfFiniteLevel_atAllLevels kk g B L
      move_power_series := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.moveOfLevelMapsToFiniteLevel_of_discretelyValuedBase L.valuation
      etRelLev := etaleFlatnessRelationOfFiniteLevel_atAllLevels kk g B L
      kr := localizationHeightLeOneIsRankOne_atAllLevels kk g B L
      minimalPrimes_finite := Desingularization.SemistableReduction.LevelSubrings.chartMinimalPrimesSpanFinite_of_discretelyValuedBaseSubfield L.valuation
      pit := principalIdealTheoremAtPoint_atAllLevels kk g B L
      ht1Inter := pointEqInterHeightOneLocalizations_atAllLevels kk g B L
      dimV := dimensionFormulaVerticalPoint_of_specialFiberDimensionFormula specialFiberDimensionFormula kk g B L }
  noeth := fun _ _ _ A hA => (isDiscreteBase_discreteSubfieldOver L).isNoetherianRing_of_fg A hA
  cuFG := closeUpSpanFG_atAllLevels kk g B L
  m1 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.polytopeMonoidFinitelyGenerated
  faceCutOutByVertices := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.faceCutOutByVertices
  curve_germ_valuation := hK
  mLocal := hM
  levEx := existsFieldOfDefinition_atAllLevels kk g B L

theorem openConditionDiscreteAtLevels : OpenConditionDiscreteAtLevels.{u} :=
  fun kk _ _ g L hK hM => valuedFieldFoundations_of_polynomialCoordinates g g.E₀ L hK hM

end Desingularization.SemistableReduction.LevelIdeals
