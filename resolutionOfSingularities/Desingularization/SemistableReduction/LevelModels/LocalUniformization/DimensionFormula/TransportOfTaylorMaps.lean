import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.MonomialityOfTaylorCoefficientIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TransportAlongAlgEquiv
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

namespace TaylorCoefficientIdeals
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

noncomputable def mapCoeffs (σ : K ≃ₐ[k] K) (S : Type) : MvPowerSeries S K →ₐ[k] MvPowerSeries S K :=
  MvPowerSeries.mapAlgHom (σ := S) (σ : K →ₐ[k] K)

theorem mapCoeffs_apply (σ : K ≃ₐ[k] K) {S : Type} (F : MvPowerSeries S K) :
    mapCoeffs σ S F = MvPowerSeries.map (σ : K →+* K) F := rfl

noncomputable def transportTaylorMap (σ : K ≃ₐ[k] K) {S : Type} (τ : K →ₐ[k] MvPowerSeries S K) : K →ₐ[k] MvPowerSeries S K :=
  (mapCoeffs σ S).comp (τ.comp (σ.symm : K →ₐ[k] K))

theorem transportTaylorMap_apply (σ : K ≃ₐ[k] K) {S : Type} (τ : K →ₐ[k] MvPowerSeries S K) (f : K) :
    transportTaylorMap σ τ f = MvPowerSeries.map (σ : K →+* K) (τ (σ.symm f)) := rfl

end TaylorCoefficientIdeals
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
