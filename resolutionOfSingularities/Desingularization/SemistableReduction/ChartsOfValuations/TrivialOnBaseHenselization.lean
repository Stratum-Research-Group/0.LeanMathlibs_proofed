import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseCharts
import Desingularization.SemistableReduction.ChartsOfValuations.ChartNormality
import Desingularization.SemistableReduction.ChartsOfValuations.DualDerivations
import Desingularization.SemistableReduction.ChartsOfValuations.HenselRootAscent
import Desingularization.SemistableReduction.ChartsOfValuations.ScaledRootDescent
import Desingularization.SemistableReduction.ChartsOfValuations.HenselizationInvariance
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts.TrivialOnBase
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem chartsIntegrallyClosed_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : ChartsIntegrallyClosed k Ω w :=
  chartsIntegrallyClosed_of_monicStandardPresentation hw (chartHasMonicStandardPresentation_of_isTrivialOnBase hw)

theorem dualDerivationsExistUnique_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : DualDerivationsExistUnique k Ω w :=
  dualDerivationsExistUnique_of_monicStandardPresentation hw (chartHasMonicStandardPresentation_of_isTrivialOnBase hw)

theorem existsChartOfAdjoinHenselRoot_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : ExistsChartOfAdjoinHenselRoot k Ω w :=
  existsChartOfAdjoinHenselRoot_of_chartsIntegrallyClosed hw (chartExtendsSameResidueField_of_isTrivialOnBase hw) (chartsIntegrallyClosed_of_isTrivialOnBase hw)

theorem descendChart_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : DescendChart k Ω w :=
  descendChart_of_descendChartOfMinDegree hw (descendChartOfMinDegree_of_isTrivialOnBase hw) (chartsIntegrallyClosed_of_isTrivialOnBase hw)

theorem descendChartScaledRoot_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : DescendChartScaledRoot k Ω w :=
  descendChartScaledRoot_of_descendChart hw (descendChart_of_isTrivialOnBase hw)

theorem localUniformizationOfAdjoinHenselRoot_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : LocalUniformizationOfAdjoinHenselRoot k Ω w :=
  localUniformizationOfAdjoinHenselRoot_of_existsChart hw (existsChartOfAdjoinHenselRoot_of_isTrivialOnBase hw) (localMonomializationSingleModel_of_isTrivialOnBase hw)

theorem descendLocalUniformization_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : DescendLocalUniformization k Ω w :=
  descendLocalUniformization_of_descendChart hw (descendChartOfMinDegree_of_isTrivialOnBase hw) (localMonomializationSingleModel_of_isTrivialOnBase hw)

variable (p : ℕ) [Fact p.Prime] [CharP k p]
include p

theorem localUniformizationOfHenselizationEq_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : LocalUniformizationOfHenselizationEq k Ω w :=
  localUniformizationOfHenselizationEq_of_ascend_descend hw (localUniformizationOfAdjoinHenselRoot_of_isTrivialOnBase hw) (descendLocalUniformization_of_isTrivialOnBase hw) (ImmediateExtensions.HenselizationPropositions.henselizationProperties p hw)

end Desingularization.SemistableReduction.Charts.TrivialOnBase
