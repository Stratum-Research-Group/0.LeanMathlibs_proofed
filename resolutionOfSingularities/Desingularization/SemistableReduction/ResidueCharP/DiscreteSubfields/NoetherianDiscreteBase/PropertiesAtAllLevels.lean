import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.CoherenceAtChartsAndPoints
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.ComplementOfOpenZeroLocus
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.CoefficientSpanFiniteness
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.CoeffVectorsSpanAtLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.ContractionFiniteGenerationAtLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.CloseUpSpanFiniteness
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.FieldOfDefinitionExistence
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.TranslationFieldOfDefinitionAtLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.EtaleFlatnessRelation
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullPropertiesAtPoints
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.VerticalDimensionFormula
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.RankOneValuationDomination
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.NormalizationFiniteTypeAtLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.TaylorStableIdealsAtAllLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.SpecialFiberDimensionFormula
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.FiniteNormalizationOverDVR
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullAndRankOneHypotheses
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.RankOneValuativeTest

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem commutativeAlgebraAtLevels_of_dimensionFormula_of_normFinite (hDim : SpecialFiberDimensionFormula.{u}) (hN : NormalizationFiniteOverDVRCharZero.{u}) : CommutativeAlgebraAtLevels.{u} where
  coh := isCoherentAtChartsAndPoints_atAllLevels
  complementOfOpenIsZeroLocus := complementOfOpenIsZeroLocus_atAllLevels
  coefFG := coeffSpanFGOfFiniteLevel_atAllLevels
  etRelLev := etaleFlatnessRelationOfFiniteLevel_atAllLevels
  rft := normalizationIsFG_atAllLevels_of_normalizationFiniteOverDVRCharZero hN
  kr := localizationHeightLeOneIsRankOne_atAllLevels
  pit := principalIdealTheoremAtPoint_atAllLevels
  ht1Inter := pointEqInterHeightOneLocalizations_atAllLevels
  domRk1 := dominatedByRankOneValuation_atAllLevels_of_normalizationIsFG (normalizationIsFG_atAllLevels_of_normalizationFiniteOverDVRCharZero hN) localizationHeightLeOneIsRankOne_atAllLevels principalIdealTheoremAtPoint_atAllLevels
  dimV := dimensionFormulaVerticalPoint_of_specialFiberDimensionFormula hDim
  transLev := translationMapsFieldOfDefinitionToPowerSeries_atAllLevels
  coefFGComb := coeffVectorsFiniteSpanOfCommonLevel_atAllLevels
  contrFG := contractionFinitelyGenerated_atAllLevels
  cuFG := closeUpSpanFG_atAllLevels
  mLocal := taylorStableIdealEqSpanTerms_atAllLevels isCoherentAtChartsAndPoints_atAllLevels
  levEx := existsFieldOfDefinition_atAllLevels

theorem dimensionFormulaVerticalPoint_atAllLevels : IsTrueOnDiscreteSubfieldsOver.{u} fun _ _ vk _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.DimensionFormulaVerticalPoint vk := dimensionFormulaVerticalPoint_of_specialFiberDimensionFormula specialFiberDimensionFormula

theorem commutativeAlgebraAtLevels : CommutativeAlgebraAtLevels.{u} := commutativeAlgebraAtLevels_of_dimensionFormula_of_normFinite specialFiberDimensionFormula normalizationFiniteOverDVRCharZero

theorem normalizationFinite_discreteSubfieldOver (kk : Type u) [Field kk] (g : RankOneBase kk) [CharZero g.Eb] (B : Subfield g.Eb) (L : DiscreteSubfieldOver g B) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizationFinite L.valuation :=
  Desingularization.SemistableReduction.LevelSubrings.normalizationFinite_of_normalizationIsFG L.valuation (normalizationIsFG_of_normalizationFiniteOverDVRCharZero normalizationFiniteOverDVRCharZero (isDiscreteBase_discreteSubfieldOver L))

theorem algebraFamilyMonoidHypotheses_discreteSubfield (kk : Type u) [Field kk] [IsAlgClosed kk] (g : RankOneBase kk) [CharZero g.Eb] (L : DiscreteSubfield g) : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AlgebraFamilyMonoidHypotheses L.valuation where
  alg :=
    { coh := isCoherentAtChartsAndPoints_atAllLevels kk g _ L, complementOfOpenIsZeroLocus := complementOfOpenIsZeroLocus_atAllLevels kk g _ L, coefFG := coeffSpanFGOfFiniteLevel_atAllLevels kk g _ L, move_finite_level := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.moveOfLevelMapsToFiniteLevel_of_discretelyValuedBase L.valuation, etRelLev := etaleFlatnessRelationOfFiniteLevel_atAllLevels kk g _ L
      normFin := normalizationFinite_discreteSubfieldOver kk g _ L, kr := localizationHeightLeOneIsRankOne_atAllLevels kk g _ L, minimalPrimes_finite := Desingularization.SemistableReduction.LevelSubrings.chartMinimalPrimesSpanFinite_of_discretelyValuedBaseSubfield L.valuation, pit := principalIdealTheoremAtPoint_atAllLevels kk g _ L
      ht1Inter := pointEqInterHeightOneLocalizations_atAllLevels kk g _ L, domRk1 := dominatedByRankOneValuation_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L) (normalizationFinite_discreteSubfieldOver kk g _ L), dimV := dimensionFormulaVerticalPoint_atAllLevels kk g _ L }
  fam := { extLev := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.extensionMapsFieldOfDefinitionToPowerSeries L.valuation, transLev := translationMapsFieldOfDefinitionToPowerSeries_atAllLevels kk g _ L, coefFGComb := coeffVectorsFiniteSpanOfCommonLevel_atAllLevels kk g _ L, contrFG := contractionFinitelyGenerated_atAllLevels kk g _ L }
  cuFG := closeUpSpanFG_atAllLevels kk g _ L
  m1 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.polytopeMonoidFinitelyGenerated
  m2 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.saturationOfGeneratorsIsPolytopeMonoid
  faceCutOutByVertices := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.faceCutOutByVertices
  exists_jacobian_parameters_at_prime_over_integers := DiscreteSubfield.existsJacobianParametersAtPrimeOverIntegers L
  taylorStableIdealEqSpan := taylorStableIdealEqSpanTerms_atAllLevels isCoherentAtChartsAndPoints_atAllLevels kk g L
  levEx := existsFieldOfDefinition_atAllLevels kk g _ L

theorem propertiesAtAllLevels (kk : Type u) [Field kk] [IsAlgClosed kk] (g : RankOneBase kk) [CharZero g.Eb] : PropertiesAtAllLevels g :=
  ⟨fun L => algebraFamilyMonoidHypotheses_discreteSubfield kk g L, fun L n => DiscreteSubfield.exists_valuation_eq_one_pairwise_sub L n⟩

end Desingularization.SemistableReduction.LevelIdeals
