import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable (k : Type u) [CommRing k]

def HomogeneousComponentsMemMonomialIdeal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) W V m,
  F.IsBlowupModel W → IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V → (∀ R ∈ V, IsLogRegular (pullback F.X F.π) R) → IsCoherentIdeal V m →
  (∀ R ∈ V, IsMonomialIdealAt (pullback F.X F.π) m R) →
  ∀ (A : Subalgebra k K), IsNormalAffineChart A → F.G.IsHomogeneous A → spec A ⊆ V →
  ∀ (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K), (∀ l, c l ∈ F.G.pc l ∧ c l ∈ A) →
    (∀ R ∈ spec A, (∑ l ∈ s, c l) ∈ m R) → ∀ l ∈ s, ∀ R ∈ spec A, c l ∈ m R

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
