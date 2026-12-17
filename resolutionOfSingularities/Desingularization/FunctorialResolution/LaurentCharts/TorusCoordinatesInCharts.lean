import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.TorusCoordinatesInCharts
universe u

section

def _root_.Desingularization.FunctorialResolution.LaurentCharts.HasInverseSquareMonomials {A : Type u} [CommRing A] [IsDomain A] {r : ℕ} (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (i : Fin C.chartCount)
    (τ : Fin r → FractionRing A) : Prop :=
  ∀ D, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (AddMonoidAlgebra.single (-(2 • Pi.single D 1)) (τ D)⁻¹) ∈ C.chartAlgebra i

end

end Desingularization.FunctorialResolution.LaurentCharts.TorusCoordinatesInCharts
