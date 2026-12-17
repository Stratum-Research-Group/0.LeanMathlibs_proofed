import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u
variable (k : Type u) [CommRing k]

def PullToExtensionIsAdmissible : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (F₀ : EquivariantBoundaryVariety k K 0) (l : ℕ) (X' : FrameOverBase F₀ l K') (N : ℕ)
  (J : IdealSheaf k K), IsBase F₀ (some N) → IsCoherentIdeal F₀.X J → (∀ R ∈ F₀.X, (idealPow F₀.π (N - 1) R : Set K) ⊆ J R) →
    X'.F.IsAdmissibleIdeal X'.F.X (pullToExtension F₀.X J)

def PullToExtensionIsCoherentHomogeneous : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (F₀ : EquivariantBoundaryVariety k K 0) (l : ℕ) (X' : FrameOverBase F₀ l K')
  (J : IdealSheaf k K), IsCoherentIdeal F₀.X J → IsCoherentIdeal X'.F.X (pullToExtension F₀.X J) ∧ X'.F.G.IsHomogeneousIdeal X'.F.X (pullToExtension F₀.X J)

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
