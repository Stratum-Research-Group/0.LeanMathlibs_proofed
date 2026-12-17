import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def IsDominatedByMonomials {j : ℕ} (F : EquivariantBoundaryVariety k K j) (I J : IdealSheaf k K) (w : LocalSeminorm k K) : Prop :=
  ∃ R ∈ normalizedBlowup F.X I, IsLogRegular (pullback F.X F.π) R ∧ w.IsCentredAt R ∧ ∃ T : Finset K, (↑T : Set K) ⊆ boundaryMonoid (pullback F.X F.π) R ∧
    pullback F.X J R ⊆ spanIn R ↑T ∧ ∀ m ∈ T, w.v m ≤ idealNorm F.X J w
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
