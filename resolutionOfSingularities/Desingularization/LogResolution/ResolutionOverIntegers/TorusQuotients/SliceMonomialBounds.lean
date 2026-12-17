import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PointwiseSlice
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k : Type u} [CommRing k]

def IsMonomiallyBoundedAt {j : ℕ} {K' : Type u} [Field K'] [Algebra k K'] (F : EquivariantBoundaryVariety k K' j) (J : IdealSheaf k K') (R : Subalgebra k K')
    (w : LocalSeminorm k K') : Prop :=
  ∃ T : Finset K', (↑T : Set K') ⊆ boundaryMonoid (pullback F.X F.π) R ∧ pullback F.X J R ⊆ spanIn R ↑T ∧ ∀ m ∈ T, w.v m ≤ idealNorm F.X J w

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PointwiseSlice
