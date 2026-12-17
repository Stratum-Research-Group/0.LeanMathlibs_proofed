import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

namespace TaylorCoefficientIdeals
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

noncomputable def mapCoordUnits (σ : K ≃ₐ[k] K) {r : ℕ} (e : Fin r → Kˣ) : Fin r → Kˣ :=
  fun i => Units.map ((σ : K →+* K) : K →* K) (e i)

theorem coe_mapCoordUnits_apply (σ : K ≃ₐ[k] K) {r : ℕ} (e : Fin r → Kˣ) (i : Fin r) : (mapCoordUnits σ e i : K) = σ (e i) := rfl

end TaylorCoefficientIdeals
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
