import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TorusFrameHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LogBlowupTower
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameDescentConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (blowupLogRegularLocus)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsDominatedByMonomials)
universe u

variable (Λ : Type u) [CommRing Λ] {nt : ℕ} (t : Fin nt → Λ)

def SeenOfLogBlowup : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j),
    BoundaryContainsParameters F t → (∀ R ∈ F.X, IsPrincipalAt F.π R) → ∀ (s t₁ m m' : IdealSheaf Λ K)
    (R : Subalgebra Λ K) (w : LocalSeminorm Λ K), F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X t₁ →
    IsCoherentIdeal (blowupLogRegularLocus F s) m → F.G.IsHomogeneousIdeal (blowupLogRegularLocus F s) m → (∀ R ∈ blowupLogRegularLocus F s, IsMonomialIdealAt (frameBoundaryIdeal F) m R) →
    (∀ R ∈ normalizedBlowup (blowupLogRegularLocus F s) m, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F) R) →
    IsCoherentIdeal (normalizedBlowup (blowupLogRegularLocus F s) m) m' → F.G.IsHomogeneousIdeal (normalizedBlowup (blowupLogRegularLocus F s) m) m' →
    (∀ R ∈ normalizedBlowup (blowupLogRegularLocus F s) m, IsMonomialIdealAt (frameBoundaryIdeal F) m' R) →
    R ∈ normalizedBlowup (normalizedBlowup (blowupLogRegularLocus F s) m) m' → R ∈ normalizedBlowup F.X t₁ → w ∈ F.normSphere → w.IsCentredAt R → IsDominatedByMonomials F s t₁ w

def LogBlowupCompEqLogBlowup : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j),
    BoundaryContainsParameters F t → (∀ R ∈ F.X, IsPrincipalAt F.π R) → ∀ (s m mm : IdealSheaf Λ K),
    F.IsAdmissibleIdeal F.X s → IsCoherentIdeal (blowupLogRegularLocus F s) m → F.G.IsHomogeneousIdeal (blowupLogRegularLocus F s) m →
    (∀ R ∈ blowupLogRegularLocus F s, IsMonomialIdealAt (frameBoundaryIdeal F) m R) → (∀ R ∈ normalizedBlowup (blowupLogRegularLocus F s) m, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F) R) →
    IsCoherentIdeal (normalizedBlowup (blowupLogRegularLocus F s) m) mm → F.G.IsHomogeneousIdeal (normalizedBlowup (blowupLogRegularLocus F s) m) mm →
    (∀ R ∈ normalizedBlowup (blowupLogRegularLocus F s) m, IsMonomialIdealAt (frameBoundaryIdeal F) mm R) →
    ∃ m'', IsCoherentIdeal (blowupLogRegularLocus F s) m'' ∧ F.G.IsHomogeneousIdeal (blowupLogRegularLocus F s) m'' ∧
      (∀ R ∈ blowupLogRegularLocus F s, IsMonomialIdealAt (frameBoundaryIdeal F) m'' R) ∧ normalizedBlowup (blowupLogRegularLocus F s) m'' = normalizedBlowup (normalizedBlowup (blowupLogRegularLocus F s) m) mm

def SeenOnCommonLogResolution : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j),
    BoundaryContainsParameters F t → (∀ R ∈ F.X, IsPrincipalAt F.π R) → ∀ (Y₁ Y₂ Y : PointSpace Λ K)
    (m₁ m₂ I₁ I₂ : IdealSheaf Λ K) (w : LocalSeminorm Λ K),
    (∃ W, F.IsBlowupModel W ∧ IsOpenSubspace Y₁ W) → (∃ W, F.IsBlowupModel W ∧ IsOpenSubspace Y₂ W) → F.G.IsCoveredByHomogeneousCharts Y₁ → F.G.IsCoveredByHomogeneousCharts Y₂ →
    (∀ R ∈ Y₁, IsLogRegular (frameBoundaryIdeal F) R) → (∀ R ∈ Y₂, IsLogRegular (frameBoundaryIdeal F) R) →
    IsCoherentIdeal Y₁ m₁ → F.G.IsHomogeneousIdeal Y₁ m₁ → (∀ R ∈ Y₁, IsMonomialIdealAt (frameBoundaryIdeal F) m₁ R) → (∀ R ∈ normalizedBlowup Y₁ m₁, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F) R) →
    IsCoherentIdeal Y₂ m₂ → F.G.IsHomogeneousIdeal Y₂ m₂ → (∀ R ∈ Y₂, IsMonomialIdealAt (frameBoundaryIdeal F) m₂ R) → (∀ R ∈ normalizedBlowup Y₂ m₂, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F) R) →
    F.IsAdmissibleIdeal F.X I₁ → IsOpenSubspace (normalizedBlowup Y₁ m₁) (normalizedBlowup F.X I₁) → F.IsAdmissibleIdeal F.X I₂ → IsOpenSubspace (normalizedBlowup Y₂ m₂) (normalizedBlowup F.X I₂) →
    IsOpenSubspace Y Y₁ → IsOpenSubspace Y Y₂ → w ∈ F.normSphere → (∃ R ∈ Y, w.IsCentredAt R) → IsDominatedByMonomials F I₁ I₂ w

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
