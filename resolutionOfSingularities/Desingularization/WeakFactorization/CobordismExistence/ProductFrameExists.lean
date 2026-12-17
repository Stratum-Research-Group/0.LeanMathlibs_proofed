import Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine.IdealsAreInvariant
import Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine.RegularityOfProduct
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParameters
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.CobordismExistence
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine

universe u

theorem exists_product_frame (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] : ExistsProductFrame k := by
  intro K L _ _ _ _ F Y I hN hR hI
  have hgood := SemistableReduction.SchemeModels.goodOfRegularUnitIdeal_of_sncIffRegularParameters k
    (LogCharts.LogChartProperties.sncIffRegularParameters k)
  have hNX := isVariety_product F hN
  have hRX := regular_product F hR
  refine ⟨⟨productWithProjectiveLine F.embedding F.gradingElement Y, F.grading,
    pullbackIdeal F.embedding Y I, hNX, product_invariantSpace F hN, pullbackIdeal_isIdeal F hN hI,
    pullbackIdeal_invariant F hN hI, fun R hR' h1 => hgood L _ _ hNX R hR' (hRX R hR') h1⟩,
    rfl, rfl, rfl, ⟨gradedIdeal_isIdeal F hN hI, gradedIdeal_invariant F hN hI, cosupport_gradedIdeal F hN hI⟩, hRX⟩

end Desingularization.WeakFactorization.CobordismExistence
