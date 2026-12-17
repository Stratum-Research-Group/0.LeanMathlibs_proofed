import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

def ExistsPointRealizingMonomialBound (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j), BoundaryContainsParameters F t → ∀ (W : PointSpace Λ K)
    (R : Subalgebra Λ K) (w : LocalSeminorm Λ K), F.IsBlowupModel W → R ∈ W → IsLogRegular (pullback F.X F.π) R →
    (∃ g, pullback F.X F.π R = spanIn R {g}) → w ∈ F.normSphere → w.IsCentredAt R →
    ∃ w' ∈ F.normSphere, ∀ J, F.IsAdmissibleIdeal F.X J →
      (∀ (T : Finset K) (c : ℝ), ↑T ⊆ boundaryMonoid (pullback F.X F.π) R → pullback F.X J R ⊆ spanIn R ↑T →
        (∀ m ∈ T, w.v m ≤ c) → idealNorm F.X J w' ≤ c) ∧
      ∃ T : Finset K, ↑T ⊆ boundaryMonoid (pullback F.X F.π) R ∧ pullback F.X J R ⊆ spanIn R ↑T ∧ ∀ m ∈ T, w.v m ≤ idealNorm F.X J w'

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
