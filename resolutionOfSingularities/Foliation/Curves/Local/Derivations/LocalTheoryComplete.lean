import Foliation.Curves.Local.Derivations.NegLogNormBasic
import Foliation.Curves.Local.Derivations.FrameTowerBasics
import Foliation.Curves.Local.Derivations.PerronPositiveBasis
import Foliation.Curves.Local.Derivations.ValueGroup
import Foliation.Curves.Local.Derivations.MonomialValuation
import Foliation.Curves.Local.Derivations.OrbitAveraging
import Foliation.Curves.Local.Derivations.BreadthNotAttained
import Foliation.Curves.Local.Derivations.HenselisedBlockRing
import Foliation.Curves.Local.Derivations.BlockHenselianHull
import Foliation.Curves.Local.Derivations.HenselianHullOverNormalBase
import Foliation.Curves.Local.Derivations.BaseChartOfFiniteData
import Foliation.Curves.Local.Derivations.ChartRings
import Foliation.Curves.Local.Derivations.ChartDescendingConstruction
import Foliation.Curves.Local.Derivations.BaseChartMonomials
import Foliation.Curves.Local.Derivations.MonomialIdealOrder
import Foliation.Curves.Local.Derivations.ChartsOfSmallEta
import Foliation.Curves.Local.Derivations.ChartEvaluationLemma
import Foliation.Curves.Local.Derivations.TaylorFormula
import Foliation.Curves.Local.Derivations.PerturbationMonomialHypothesis
import Foliation.Curves.Local.Derivations.BasisFieldsChartChange
import Foliation.Curves.Local.Derivations.BoundedDerivationsThickTower
import Foliation.Curves.Local.Derivations.FormValuationFinite
import Foliation.Curves.Local.Derivations.ExtendedPartialDerivDualBasis
import Foliation.Curves.Local.Derivations.FormValuationDifferential
import Foliation.Curves.Local.Derivations.FormValuationRestriction
import Foliation.Curves.Local.Derivations.FormLieDerivative
import Foliation.Curves.Local.Derivations.FormOrthogonality
import Foliation.Curves.Local.Derivations.HensInHenselisationOfNormal
import Foliation.Curves.Local.Derivations.HenselisationNormalForm
import Foliation.Curves.Local.Derivations.HenselisationAlgebraic
import Foliation.Curves.Local.Derivations.HenselizationNormal
import Foliation.Curves.Local.Derivations.HenselizationRegular
import Foliation.Curves.Local.Derivations.HenselizationDerivation
import Foliation.Curves.Local.Derivations.IntegersOfAlgClosure
import Foliation.Curves.Local.Derivations.ChartGoodRestrictionCompat
import Foliation.Curves.Local.Derivations.LogDerivationsFree
import Foliation.Curves.Local.Derivations.MaximalThickTowerDerivations
import Foliation.Curves.Local.Derivations.MaximalThickTowers
import Foliation.Curves.Local.Derivations.ChartGoodRestrictionCompat
import Foliation.Curves.Local.Derivations.HenselizationLocalIndEtale
import Foliation.Curves.Local.Derivations.HenselizationFieldNormalForm
import Foliation.Curves.Local.Derivations.NegLogNormBasic
import Foliation.Curves.Local.Derivations.FrameTowerBasics
import Foliation.Algebra.DerivationAlgebraicExtension
import Foliation.Algebra.HenselianValuationRing
import Foliation.Algebra.Kurschak
import Foliation.Algebra.OstrowskiAlgClosed

universe u

namespace Foliation.Curves.Local.Derivations

theorem allStatements_of_std {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω] (K : IntermediateField k Ω)
    (F : MonomialFrame K) (h : IsStandardFramedSetup K F) :
    HenselizationInIsHenselizationOfNormal K ∧ HenselizationInNormalForm K ∧ HenselizationInIsAlgebraic K ∧ HenselizationInIntegrallyClosed K ∧ HenselizationInPolynomialRegularLocal K ∧ HenselizationInUnionAbsorbs K ∧ DerivationPreservesHenselizationIn K ∧ IntegersOfAlgClosureEqHenselizationIn K ∧ PerronPositiveBasisExists ∧
    ValueGroupAndRankBounds K F ∧ MonomialExpansionFacts K F ∧ HenselisationFixedFieldAveraging K ∧ BreadthNotAttainedAndApproximation K F ∧ BlockRingHenselisationAndEvaluation K F ∧ FiniteSetInBlockRingOfFine K F ∧ BlockRingHenselisationOverHenselianBase K F ∧ ExistsBaseWithRequirements K F ∧
    ChartRingsRegularHenselisation K F ∧ BaseMonomialMembership K F ∧ ChartMonomialDivisibilityIff K F ∧ ExistsChartWithRequirements K F ∧ ExistsChartSmallEtaWithRequirements K F ∧ ChartEvaluationProperties K F ∧ ChartDerivationLatticeBasis K F ∧
    ChartTaylorEstimate K F ∧ ChartGoodPerturbationInvariance K F ∧ ChartLatticeComparison K F ∧ ChartDerivationsMonomialAndBounded K F ∧ MaxThickTowerDerivationStructure K F ∧ FormValuationIsUltrametric K F ∧ ExistsMaxThickTower K F ∧
    ThickTowerDerivationDualBasis K F ∧ FormValuationOfDifferentialEqBreadth K F ∧ FormRestrictionSurjectiveKernelValuation K F ∧ LieDerivativeOnForms K F ∧ FormsOrthogonalOfGradedIndependent K F ∧
    TowerFieldsBasicFacts K F ∧ ChartGoodAndLambdaIffRestriction K F ∧ HenselianFieldNormalForm K ∧ HensInLocalIndEtale K ∧ AddValBasicProperties (k := k) (Ω := Ω) := by
  have : IsUltrametricDist Ω := h.1.2.1
  have : CharZero k := h.1.1
  have e2a := henselizationInIsHenselizationOfNormal K
  have e2b := henselizationInNormalForm K
  have e2c := henselizationInIsAlgebraic K
  have e2e := henselizationInUnionAbsorbs K
  have e2cN := isIntegrallyClosed_henselizationIn K e2b h.1
  have e2d := henselizationIn_adjoin_isRegularLocalRing K e2a
  have e2f := derivation_mapsTo_henselizationIn K e2b h.1
  have e4 := integersOfAlgClosureEqHenselizationIn K Algebra.algClosedOfHenselianDivisibleAlgClosedResidue.{u,0} Algebra.unitBallHenselianOfComplete.{u} h.1
  have d1 := valueGroupAndRankBounds K F h
  have l1 := c1L1 K F h
  have l2 := henselisationFixedFieldAveraging_of_std K F h
  have l3 := breadthNotAttainedAndApproximation K F h
  have l4p := blockRingHenselisationAndEvaluation K F h e2a
  have l4 := finiteSetInBlockRingOfFine K F h e2b e4 d1 l1 l3
  have l5 := c1L5 K F h e2a e2b
  have l6 := existsBaseWithRequirements K F h e2b e4 l1 d1
  have l7 := c1L7 K F h l1 e2a e2d e2e l5
  have l8 := existsChartWithRequirements K F h d1 l4 l5 l6 l7
  have d5 := baseMonomialMembership K F h l1 l7
  have d7 := chartMonomialDivisibilityIff K F h l1 l7
  have d8 := existsChartSmallEtaWithRequirements K F h l8
  have l10 := chartDerivationLatticeBasis h l1 l7 e2e e2f Algebra.derivationExtendsUniquelyAlgebraic.{u,u,u,u}
  have l9 := chartEvaluationProperties h l1 l4 l4p l5 l7 l10
  have l11 := chartTaylorEstimate h l1 l5 l7 l10
  have l12 := chartGoodPerturbationInvariance h l5 l7 d5
  have l13 := chartLatticeComparison K F h l7 l10
  have l14 := chartDerivationsMonomialAndBounded K F h d1 l7 d8 l10
  have l15 := maxThickTowerDerivationStructure K F h Algebra.kurschakCompletionAlgClosed.{u} d8 l10 l14
  have l17 := existsMaxThickTower K F h
  have l16 := formValuationIsUltrametric K F h l15
  have l18 := thickTowerDerivationDualBasis K F h l10 l14 l15
  have l19 := formValuationOfDifferentialEqBreadth K F h l8 l10 l14 l15 l17
  have l20 := formRestrictionSurjectiveKernelValuation K F h l8 l10 l14 l15 l17
  have l21 := lieDerivativeOnForms K F h l15
  have l22 := formsOrthogonalOfGradedIndependent K F h l15
  exact ⟨e2a, e2b, e2c, e2cN, e2d, e2e, e2f, e4, perronPositiveBasisExists, d1, l1, l2, l3, l4p, l4, l5, l6, l7, d5, d7,
    l8, d8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22,
    towerFieldsBasicFacts K F h, chartGoodAndLambdaIffRestriction K F h l7, exists_normalForm_of_mem_henselizationField K, henselizationIn_localIndEtale_over_localizationAtContraction K, addValBasicProperties⟩

end Foliation.Curves.Local.Derivations
