import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SameTranscendenceDegree.GoodChartInduction
import Desingularization.SemistableReduction.SameTranscendenceDegree.MonomializationOfTerminal
import Desingularization.SemistableReduction.SameTranscendenceDegree.GoodChartOfPotentialZero
import Desingularization.SemistableReduction.SameTranscendenceDegree.MultipleChartSameValueGroup
import Desingularization.SemistableReduction.SameTranscendenceDegree.NormalizedMultipleChart
import Desingularization.SemistableReduction.SameTranscendenceDegree.SmallFactorRecentering
import Desingularization.SemistableReduction.SameTranscendenceDegree.KrasnerApproximation
import Desingularization.SemistableReduction.SameTranscendenceDegree.PotentialProgress
import Desingularization.SemistableReduction.SameTranscendenceDegree.AdicExpansionRootCount
import Desingularization.SemistableReduction.SameTranscendenceDegree.TopDominantIndexCalculus
import Desingularization.SemistableReduction.SameTranscendenceDegree.RootCountResidueClass
import Desingularization.SemistableReduction.SameTranscendenceDegree.ExchangedFieldState
import Desingularization.SemistableReduction.SameTranscendenceDegree.PerronToricCoordinates
import Desingularization.SemistableReduction.SameTranscendenceDegree.ChartUpDownValueOutsideGroup
import Desingularization.SemistableReduction.SameTranscendenceDegree.ChartUpDownSameValueGroup
import Desingularization.SemistableReduction.SameTranscendenceDegree.ExpansionInCoordinates
import Desingularization.SemistableReduction.SameTranscendenceDegree.RecenterUnitFiber
import Desingularization.SemistableReduction.SameTranscendenceDegree.ReducedPolynomial
import Desingularization.SemistableReduction.SameTranscendenceDegree.FarPrimitiveElement
import Desingularization.SemistableReduction.SameTranscendenceDegree.SeparableOfJacobian
import Desingularization.SemistableReduction.SameTranscendenceDegree.DescendChart
import Desingularization.SemistableReduction.AbhyankarInequality.SeparableHenselizationTheorems
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseHenselization
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts.LocalMonomialization
open Desingularization.SemistableReduction.ImmediateExtensions (IsTrivialOnBase)

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem topDominantIndexCalculus_of_isTrivialOnBase (hw : IsTrivialOnBase k Ω w) : TopDominantIndexCalculus Ω w :=
  topDominantIndexCalculus_of_newtonPolygonRootCount (ImmediateExtensions.HenselizationPropositions.newtonPolygonRootCount hw)

theorem goodChartOfPotentialZero_of_isTrivialOnBase (hw : IsTrivialOnBase k Ω w) : GoodChartOfPotentialZero k Ω w :=
  goodChartOfPotentialZero_of_toricRefinement hw (Charts.TrivialOnBase.toricChartAdjoin_of_isTrivialOnBase hw) (Charts.TrivialOnBase.toricRefinement_of_isTrivialOnBase hw)

theorem potentialProgress_of_isTrivialOnBase (hw : IsTrivialOnBase k Ω w) : PotentialProgress k Ω w :=
  Desingularization.SemistableReduction.GoodCharts.potentialProgress_of_isTrivialOnBase hw (ImmediateExtensions.HenselizationPropositions.henselizationIsImmediateIdempotent hw) (ImmediateExtensions.HenselizationPropositions.ratRankResTrdegImmediateAndMonotone hw)

theorem descendChart_of_isTrivialOnBase (hw : IsTrivialOnBase k Ω w) : DescendChart k Ω w :=
  descendChart_of_descendChartScaledRoot (Charts.TrivialOnBase.descendChartScaledRoot_of_isTrivialOnBase hw) (Charts.TrivialOnBase.chartsIntegrallyClosed_of_isTrivialOnBase hw) (Charts.TrivialOnBase.toricRefinement_of_isTrivialOnBase hw)

theorem exchangedFieldIsState_of_isTrivialOnBase (hw : IsTrivialOnBase k Ω w) : ExchangedFieldIsState k Ω w :=
  exchangedFieldIsState_of_abhyankarInequality hw (ImmediateExtensions.HenselizationPropositions.ratRankResTrdegImmediateAndMonotone hw) (ImmediateExtensions.HenselizationPropositions.abhyankarInequality hw)

theorem perronToricCoordinates_of_isTrivialOnBase (hw : IsTrivialOnBase k Ω w) : PerronToricCoordinates k Ω w :=
  perronToricCoordinates_of_abhyankarInequality hw Charts.TrivialOnBase.perronMultiplicative (ImmediateExtensions.HenselizationPropositions.abhyankarInequality hw)

theorem chartUpDownValueOutsideGroup_of_isTrivialOnBase (hw : IsTrivialOnBase k Ω w) : ChartUpDownValueOutsideGroup k Ω w :=
  chartUpDownValueOutsideGroup_of_descendChart_toricRefinement hw (Charts.TrivialOnBase.existsChartOfAdjoinHenselRoot_of_isTrivialOnBase hw) (descendChart_of_isTrivialOnBase hw) (Charts.TrivialOnBase.toricRefinement_of_isTrivialOnBase hw)

theorem chartUpDownSameValueGroup_of_isTrivialOnBase (hw : IsTrivialOnBase k Ω w) : ChartUpDownSameValueGroup k Ω w :=
  chartUpDownSameValueGroup_of_descendChart_toricRefinement hw (Charts.TrivialOnBase.existsChartOfAdjoinHenselRoot_of_isTrivialOnBase hw) (descendChart_of_isTrivialOnBase hw) (Charts.TrivialOnBase.toricRefinement_of_isTrivialOnBase hw)

theorem existsFarPrimitiveElement_of_isTrivialOnBase (hw : IsTrivialOnBase k Ω w) : ExistsFarPrimitiveElement k Ω w :=
  Desingularization.SemistableReduction.GoodCharts.existsFarPrimitiveElement_of_isTrivialOnBase hw

variable (p : ℕ) [Fact p.Prime] [CharP k p]
include p

theorem smallFactorAndRecentring_of_isTrivialOnBase (hw : IsTrivialOnBase k Ω w) : SmallFactorAndRecentring k Ω w p :=
  smallFactorAndRecentring_of_toricRefinement hw (Charts.TrivialOnBase.toricRefinement_of_isTrivialOnBase hw) (ImmediateExtensions.HenselizationPropositions.henselizationIsImmediateIdempotent hw) (ImmediateExtensions.HenselizationPropositions.henselizationIsConjugateIsometric p hw)
    (ImmediateExtensions.HenselizationPropositions.infDistLeRootOfPPowApprox p hw)

theorem existsFarRootApprox_of_isTrivialOnBase (hw : IsTrivialOnBase k Ω w) : ExistsFarRootApprox k Ω w p :=
  existsFarRootApprox_of_henselization_krasner (ImmediateExtensions.HenselizationPropositions.henselizationIsImmediateIdempotent hw) (ImmediateExtensions.HenselizationPropositions.henselizationIsConjugateIsometric p hw) (ImmediateExtensions.HenselizationPropositions.conjugateIsometricHenselianAndGoesUp hw)
    (ImmediateExtensions.HenselizationPropositions.krasnerLemma hw) (ImmediateExtensions.HenselizationPropositions.separableGeneratorApproxFromBase p hw) (ImmediateExtensions.HenselizationPropositions.frobeniusApproxOfStableDiscs p hw)

theorem expansionInCoordinates_of_isTrivialOnBase (hw : IsTrivialOnBase k Ω w) : ExpansionInCoordinates k Ω w :=
  Desingularization.SemistableReduction.GoodCharts.expansionInCoordinates_of_isTrivialOnBase hw (ImmediateExtensions.HenselizationPropositions.newtonHenselPolynomial p hw)

theorem existsReducedPolynomial_of_isTrivialOnBase (hw : IsTrivialOnBase k Ω w) : ExistsReducedPolynomial k Ω w p :=
  existsReducedPolynomial_of_rootCountResidueClassExpand (rootCountResidueClassExpand_of_newtonPolygonRootCount (k := k) (ImmediateExtensions.HenselizationPropositions.newtonPolygonRootCount hw))

theorem multipleChartOfSameValueGroup_of_existsExchangePoint_existsTaylorMap (hw : IsTrivialOnBase k Ω w) (hE : ExistsExchangePoint k Ω w) (hT : ExistsTaylorMap k Ω w) : MultipleChartOfSameValueGroup k Ω w p :=
  multipleChartOfSameValueGroup_of_normalized hw (multipleChartOfSameValueGroupNormalized hw (Charts.TrivialOnBase.chartHasMonicStandardPresentation_of_isTrivialOnBase hw) (Charts.TrivialOnBase.dualDerivationsExistUnique_of_isTrivialOnBase hw)
    (ImmediateExtensions.HenselizationPropositions.dualDerivationDetectsPthPowers_of_dualDerivationsExistUnique p hw (Charts.TrivialOnBase.dualDerivationsExistUnique_of_isTrivialOnBase hw)) (topDominantIndexCalculus_of_isTrivialOnBase hw) (adicExpansionRootCount_of_topDominantIndexCalculus (topDominantIndexCalculus_of_isTrivialOnBase hw)) hE hT
    (exchangedFieldIsState_of_isTrivialOnBase hw) (chartUpDownSameValueGroup_of_isTrivialOnBase hw)) (ImmediateExtensions.HenselizationPropositions.henselizationIsImmediateIdempotent hw) (ImmediateExtensions.HenselizationPropositions.henselizationIsConjugateIsometric p hw) (ImmediateExtensions.HenselizationPropositions.infDistLeRootOfPPowApprox p hw)
    (ImmediateExtensions.HenselizationPropositions.pPowApproxFarFromPPowers p hw)

theorem monomializationOfTerminal_of_existsExchangePoint_existsTaylorMap (hw : IsTrivialOnBase k Ω w) (hE : ExistsExchangePoint k Ω w) (hT : ExistsTaylorMap k Ω w) (hMultChartValueOutsideGroup : MultipleChartOfValueOutsideGroup k Ω w p)
    (hD : DescentFromAdjoin k Ω w) : LocalMonomialization.MonomializationOfTerminal k Ω w :=
  monomializationOfTerminal_of_existsGoodChartSmallForAllStates hw (existsGoodChartSmallForAllStates_of_goodChartOfPotentialZero (goodChartOfPotentialZero_of_isTrivialOnBase hw) hMultChartValueOutsideGroup (multipleChartOfSameValueGroup_of_existsExchangePoint_existsTaylorMap p hw hE hT) (smallFactorAndRecentring_of_isTrivialOnBase p hw) (existsFarRootApprox_of_isTrivialOnBase p hw) hD (potentialProgress_of_isTrivialOnBase hw))
    (Charts.TrivialOnBase.localMonomializationSingleModel_of_isTrivialOnBase hw) (Charts.TrivialOnBase.localUniformizationOfHenselizationEq_of_isTrivialOnBase p hw) (Charts.TrivialOnBase.chartMonomialProperties_of_isTrivialOnBase hw) (ImmediateExtensions.HenselizationPropositions.ratRankResTrdegImmediateAndMonotone hw)
    (ImmediateExtensions.HenselizationPropositions.henselizationIsImmediateIdempotent hw) (ImmediateExtensions.HenselizationPropositions.abhyankarInequality hw)

end Desingularization.SemistableReduction.GoodCharts.LocalMonomialization
