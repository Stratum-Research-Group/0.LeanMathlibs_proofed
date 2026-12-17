import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CubeTower
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable (k : Type u) [CommRing k]

def IsSeenMonomiallyTransfersAcrossBlowups {m : ℕ} (t : Fin m → k) : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ)
  (F : EquivariantBoundaryVariety k K j) (s I r : IdealSheaf k K) (U : PointSpace k K) (w : LocalSeminorm k K), (∀ R ∈ F.X, IsPrincipalAt F.π R) → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t →
  F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X I → F.IsAdmissibleIdeal F.X r → IsOpenSubspace U (normalizedBlowup F.X I) → IsOpenSubspace U (normalizedBlowup F.X r) →
  (∀ R ∈ U, IsLogRegular (pullback F.X F.π) R) → w ∈ F.tube F.X → (∃ R ∈ U, w.IsCentredAt R) → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt F s I w → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt F s r w

def ExistsLogBlowupCenterSpanningMonomials {m : ℕ} (t : Fin m → k) : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ)
  (F : EquivariantBoundaryVariety k K j) (W : PointSpace k K) (R : Subalgebra k K) (T : Finset K) (w : LocalSeminorm k K), (∀ R ∈ F.X, IsPrincipalAt F.π R) →
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t →
  F.IsBlowupModel W → R ∈ W → IsLogRegular (pullback F.X F.π) R → w ∈ F.tube F.X → w.IsCentredAt R →
  (↑T : Set K) ⊆ boundaryMonoid (pullback F.X F.π) R → T.Nonempty →
  ∃ (V : PointSpace k K) (J : IdealSheaf k K) (R'' : Subalgebra k K), IsGoodOverBase F.X F.π V ∧ R ∈ V ∧ IsCoherentIdeal V J ∧
    (∀ R' ∈ V, IsMonomialIdealAt (pullback F.X F.π) J R') ∧ R'' ∈ normalizedBlowup V J ∧ R ≤ R'' ∧ w.IsCentredAt R'' ∧
    ∃ t₀ ∈ T, (↑T : Set K) ⊆ spanIn R'' {t₀}

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
