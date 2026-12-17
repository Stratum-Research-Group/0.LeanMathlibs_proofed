import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseHenselization
import Desingularization.SemistableReduction.ChartsOfValuations.LogJacobian
import Desingularization.SemistableReduction.ChartsOfValuations.ProductChartEpsilonBound
import Desingularization.SemistableReduction.ChartsOfValuations.GaussExtensionRankTrdeg
import Desingularization.SemistableReduction.ChartsOfValuations.ProductCharts
import Desingularization.SemistableReduction.ChartsOfValuations.ValuationIndependence
import Desingularization.SemistableReduction.ChartsOfValuations.RankTrdegHenselization
import Desingularization.SemistableReduction.ChartsOfValuations.GaussTupleAtlas
import Desingularization.SemistableReduction.ChartsOfValuations.EpsilonNearnessLogJacobian
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts.TrivialOnBase
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem logJacobianExistsUniqueMul_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : LogJacobianExistsUniqueMul k Ω w :=
  logJacobianExistsUniqueMul_of_dual_monomial hw (dualDerivationsExistUnique_of_isTrivialOnBase hw) (chartMonomialProperties_of_isTrivialOnBase hw)

theorem logJacobianProperties_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : LogJacobianProperties k Ω w :=
  logJacobianProperties_of_existsUniqueMul hw (logJacobianExistsUniqueMul_of_isTrivialOnBase hw) (localMonomializationSingleModel_of_isTrivialOnBase hw)

theorem gaussExtensionRatRankResTrdeg_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : GaussExtensionRatRankResTrdeg k Ω w :=
  gaussExtensionRatRankResTrdeg_of_abhyankarInequality hw (ImmediateExtensions.HenselizationPropositions.abhyankarInequality hw)

omit [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] in
theorem chartsIntegrallyClosed_of_perfectField {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] [PerfectField k] [IsAlgClosed Ω]
    (w : Valuation Ω ℝ≥0) (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) : ChartsIntegrallyClosed k Ω w :=
  chartsIntegrallyClosed_of_monicStandardPresentation hw (chartHasMonicStandardPresentation_of_existsMonogenic hw (existsMonogenicPresentation_of_trivial_on_base hw))

theorem existsAtlasAdjoinGaussTuple : FormalFlows.ExistsAtlasAdjoinGaussTuple :=
  existsAtlasAdjoinGaussTuple_of_chartsIntegrallyClosed fun _ _ _ _ _ _ _ w hw => chartsIntegrallyClosed_of_perfectField w hw

end Desingularization.SemistableReduction.Charts.TrivialOnBase
