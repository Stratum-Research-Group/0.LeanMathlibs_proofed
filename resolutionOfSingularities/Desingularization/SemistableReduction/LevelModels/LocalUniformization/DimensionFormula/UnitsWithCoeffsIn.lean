import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TermDivisor
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorCoeffSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

namespace UnitsWithCoefficients
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem hasCoeffsIn_span_C (R : Subalgebra vk.integer K) {σ : Type} (g : K) :
    HasCoeffsIn (span R {g}) (C g : MvPowerSeries σ K) := by
  classical
  intro d; rw [coeff_C]; split_ifs
  · exact Submodule.subset_span rfl
  · exact (Submodule.span R {g}).zero_mem

end UnitsWithCoefficients
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
