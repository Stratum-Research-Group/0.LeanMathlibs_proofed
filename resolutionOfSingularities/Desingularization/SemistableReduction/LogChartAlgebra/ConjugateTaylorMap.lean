import Desingularization.SemistableReduction.LogChartAlgebra.TaylorCoeffSpanMonomial
import Desingularization.SemistableReduction.LogChartAlgebra.LogCoordTransport
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts

universe u

namespace TaylorCoeffSpans

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

noncomputable def mapCoeffs (σ : K ≃ₐ[k] K) (S : Type) : MvPowerSeries S K →ₐ[k] MvPowerSeries S K :=
  MvPowerSeries.mapAlgHom (σ := S) (σ : K →ₐ[k] K)

theorem mapCoeffs_apply (σ : K ≃ₐ[k] K) {S : Type} (F : MvPowerSeries S K) :
    mapCoeffs σ S F = MvPowerSeries.map (σ : K →+* K) F := rfl

noncomputable def conjTaylorMap (σ : K ≃ₐ[k] K) {S : Type} (τ : K →ₐ[k] MvPowerSeries S K) : K →ₐ[k] MvPowerSeries S K :=
  (mapCoeffs σ S).comp (τ.comp (σ.symm : K →ₐ[k] K))

theorem conjTaylorMap_apply (σ : K ≃ₐ[k] K) {S : Type} (τ : K →ₐ[k] MvPowerSeries S K) (f : K) :
    conjTaylorMap σ τ f = MvPowerSeries.map (σ : K →+* K) (τ (σ.symm f)) := rfl

end TaylorCoeffSpans

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
