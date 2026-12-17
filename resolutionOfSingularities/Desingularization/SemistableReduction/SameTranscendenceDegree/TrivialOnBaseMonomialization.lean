import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SameTranscendenceDegree.TrivialOnBaseReductions
import Desingularization.SemistableReduction.SameTranscendenceDegree.MultipleChartValueOutsideGroup
import Desingularization.SemistableReduction.SameTranscendenceDegree.DescentFromAdjoin
import Desingularization.SemistableReduction.AbhyankarInequality.NewtonHenselSquareSystem
import Desingularization.SemistableReduction.SameTranscendenceDegree.ExchangePoint
import Desingularization.SemistableReduction.SameTranscendenceDegree.TaylorMap
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts.LocalMonomialization
open Desingularization.SemistableReduction.ImmediateExtensions (IsTrivialOnBase)

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime] [CharP k p]
include p

theorem multipleChartOfValueOutsideGroup_of_isTrivialOnBase (hw : IsTrivialOnBase k Ω w) : MultipleChartOfValueOutsideGroup k Ω w p :=
  multipleChartOfValueOutsideGroup_of_toricRefinement hw (Charts.TrivialOnBase.chartHasMonicStandardPresentation_of_isTrivialOnBase hw) (perronToricCoordinates_of_isTrivialOnBase hw) (expansionInCoordinates_of_isTrivialOnBase p hw) (existsReducedPolynomial_of_isTrivialOnBase p hw) (recenterUnitFiber_of_isTrivialOnBase hw) (exchangedFieldIsState_of_isTrivialOnBase hw)
    (chartUpDownValueOutsideGroup_of_isTrivialOnBase hw) (Charts.TrivialOnBase.toricRefinement_of_isTrivialOnBase hw)

theorem descentFromAdjoin_of_isTrivialOnBase (hw : IsTrivialOnBase k Ω w) : DescentFromAdjoin k Ω w :=
  descentFromAdjoin_of_descendChart_of_toricRefinement hw (descendChart_of_isTrivialOnBase hw) (Charts.TrivialOnBase.toricRefinement_of_isTrivialOnBase hw)

theorem existsExchangePoint_of_isTrivialOnBase (hw : IsTrivialOnBase k Ω w) : ExistsExchangePoint k Ω w :=
  existsExchangePoint_of_newtonHenselSquareSystem hw (ImmediateExtensions.HenselizationPropositions.newtonHenselSquareSystem_of_isTrivialOnBase hw) isSeparableOfJacobianNeZero (existsFarPrimitiveElement_of_isTrivialOnBase hw)

theorem existsTaylorMap_of_isTrivialOnBase (hw : IsTrivialOnBase k Ω w) : ExistsTaylorMap k Ω w :=
  existsTaylorMap hw (topDominantIndexCalculus_of_isTrivialOnBase hw) (Charts.TrivialOnBase.chartMonomialProperties_of_isTrivialOnBase hw)

theorem monomializationOfTerminal_of_isTrivialOnBase (hw : IsTrivialOnBase k Ω w) : LocalMonomialization.MonomializationOfTerminal k Ω w :=
  monomializationOfTerminal_of_existsExchangePoint_existsTaylorMap p hw (existsExchangePoint_of_isTrivialOnBase p hw) (existsTaylorMap_of_isTrivialOnBase p hw) (multipleChartOfValueOutsideGroup_of_isTrivialOnBase p hw) (descentFromAdjoin_of_isTrivialOnBase p hw)

end Desingularization.SemistableReduction.GoodCharts.LocalMonomialization
