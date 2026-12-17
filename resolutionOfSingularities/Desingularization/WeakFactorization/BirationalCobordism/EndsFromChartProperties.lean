import Desingularization.WeakFactorization.CobordismEnds.EndsFromPrincipalWeightedPowers
import Desingularization.WeakFactorization.CobordismEnds.WeightedPowersPrincipalOnBlowup
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.BirationalCobordism

universe u

theorem endsOfCobordism_of_chart_properties (k : Type u) [Field k] [Desingularization.PerfectBaseField k] {K L : Type u} [Field K] [Algebra k K] [Field L]
    [Algebra k L] (F : Desingularization.WeakFactorization.GradedExtension k K L) (Y : Desingularization.LogRegularModels.Model k K) (I : Desingularization.LogRegularModels.IdealSheaf k K) (a₀ b₀ : ℕ)
    (J0 Jinf : ℕ → Desingularization.LogRegularModels.IdealSheaf k K) (D : Desingularization.LogRegularModels.IdealSheaf k L)
    (hE : BlowupWeightsNonempty k F Y I a₀ b₀ J0 Jinf D) (hD : BasicOpenChart k F Y I a₀ b₀ J0 Jinf D)
    (hC : SlicesCoveredByCharts k F Y I a₀ b₀ J0 Jinf D) (_hQ : QuotientsAreCharts k F Y I a₀ b₀ J0 Jinf D)
    (_hI : QuotientIndependentOfDegree k F Y I a₀ b₀ J0 Jinf D) : EndsOfCobordism k F Y I a₀ b₀ J0 Jinf D := by
  exact Desingularization.WeakFactorization.CobordismEnds.endsOfCobordism_of_weightedPowerPrincipalOnBlowup
    (Desingularization.WeakFactorization.CobordismEnds.weightedPowerPrincipalOnBlowup k) F Y I a₀ b₀ J0 Jinf D hE hD hC

end Desingularization.WeakFactorization.BirationalCobordism
