import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LiesOver
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

def ExistsRegularLogBlowupDescent {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (s₀ I : IdealSheaf Λ K) : Prop :=
  ∃ (m t₀ : IdealSheaf Λ K) (D : PointSpace Λ K),
    IsCoherentIdeal (blowupLogRegularLocus F s₀) m ∧ F.G.IsHomogeneousIdeal (blowupLogRegularLocus F s₀) m ∧ (∀ R ∈ blowupLogRegularLocus F s₀, IsMonomialIdealAt (frameBoundaryIdeal F) m R) ∧
    (∀ R ∈ normalizedBlowup (blowupLogRegularLocus F s₀) m, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F) R) ∧
    F.IsAdmissibleIdeal F.X t₀ ∧ D ⊆ normalizedBlowup F.X t₀ ∧
    (∀ R ∈ D, IsLogRegular (pullback F.X F.π) R ∧ IsPrincipalAt (pullback F.X I) R ∧ IsPrincipalAt (pullback F.X s₀) R) ∧
    ∀ w ∈ F.normSphere, IsDominatedByMonomials F s₀ unitIdeal w → (∃ R ∈ D, w.IsCentredAt R) ∧
      (IsDominatedByMonomials F s₀ I w → ∃ m', IsCoherentIdeal (normalizedBlowup (blowupLogRegularLocus F s₀) m) m' ∧ F.G.IsHomogeneousIdeal (normalizedBlowup (blowupLogRegularLocus F s₀) m) m' ∧
        (∀ R ∈ normalizedBlowup (blowupLogRegularLocus F s₀) m, IsMonomialIdealAt (frameBoundaryIdeal F) m' R) ∧
        ∃ R ∈ D, R ∈ normalizedBlowup (normalizedBlowup (blowupLogRegularLocus F s₀) m) m' ∧ w.IsCentredAt R)

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent
