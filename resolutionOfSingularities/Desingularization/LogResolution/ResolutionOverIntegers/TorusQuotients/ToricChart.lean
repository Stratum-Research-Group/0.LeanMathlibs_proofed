import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

def IsLaurentMonomial {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K} (c : BoundaryZariskiChart p π U) {l : ℕ} (v : Fin l → K') (χ : K') :
    Prop :=
  ∃ (a : Fin c.n → ℤ) (b : Fin l → ℤ), (∀ i, i ∉ c.C.xs → a i = 0) ∧
    χ = (∏ i, (algebraMap K K' ((c.σ (c.C.coord i) : c.A) : K)) ^ a i) * ∏ j, v j ^ b j

def toricChart (B : Subalgebra k K) (E : Set K') : Subalgebra k K' :=
  normalization (Algebra.adjoin k (((mapToExtensionField (K' := K') B : Subalgebra k K') : Set K') ∪ E))
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
