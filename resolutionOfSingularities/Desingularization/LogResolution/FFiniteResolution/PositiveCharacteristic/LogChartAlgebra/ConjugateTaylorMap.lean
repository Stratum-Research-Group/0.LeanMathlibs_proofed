import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.TaylorCoefficientIdealMonomial
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraMapAlgEquiv
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace TaylorCoefficientIdeals
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

noncomputable def mapCoeffs (σ : K ≃ₐ[k] K) (S : Type) : MvPowerSeries S K →ₐ[(⊥ : Subfield k)] MvPowerSeries S K :=
  (MvPowerSeries.mapAlgHom (σ := S) (σ : K →ₐ[k] K)).restrictScalars (⊥ : Subfield k)

theorem mapCoeffs_apply (σ : K ≃ₐ[k] K) {S : Type} (F : MvPowerSeries S K) :
    mapCoeffs σ S F = MvPowerSeries.map (σ : K →+* K) F := rfl

noncomputable def conjTaylorMap (σ : K ≃ₐ[k] K) {S : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries S K) : K →ₐ[(⊥ : Subfield k)] MvPowerSeries S K :=
  (mapCoeffs σ S).comp (τ.comp ((σ.symm : K →ₐ[k] K).restrictScalars (⊥ : Subfield k)))

theorem conjTaylorMap_apply (σ : K ≃ₐ[k] K) {S : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries S K) (f : K) :
    conjTaylorMap σ τ f = MvPowerSeries.map (σ : K →+* K) (τ (σ.symm f)) := rfl

end TaylorCoefficientIdeals
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
