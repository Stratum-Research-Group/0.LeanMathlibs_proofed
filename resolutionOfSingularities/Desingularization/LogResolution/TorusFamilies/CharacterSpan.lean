import Desingularization.LogResolution.TorusFamilies.NonunitsIdeal
open scoped BigOperators
namespace Desingularization.LogResolution.Torification.HomogeneousLogCoords
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.Torification.HomogeneousCoordinates Desingularization.LogResolution.FrameTowers
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'}

def characterSpan {r c : ℕ} (R' : Subalgebra k K') (Q : AddSubmonoid (Fin r → ℤ)) (χ : ExponentLattice r c → K') (wt : ExponentLattice r c →+ ℤ)
    (l : ℤ) : Submodule (weightZeroSubalgebra i R') K' :=
  Submodule.span (weightZeroSubalgebra i R') {h | ∃ x ∈ extendedMonoid Q c, wt x = l ∧ h = χ x}

end Desingularization.LogResolution.Torification.HomogeneousLogCoords
