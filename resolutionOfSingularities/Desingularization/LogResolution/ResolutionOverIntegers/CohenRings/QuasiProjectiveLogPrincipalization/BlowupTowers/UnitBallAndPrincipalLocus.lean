import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitBallConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogStepPreservation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal dominatingPart)
universe u

variable (Λ : Type u) [CommRing Λ] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) {nt : ℕ} (t : Fin nt → Λ)

def SncPrincipalLocusIsOpenInvariant : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j),
    BoundaryContainsParameters F t → (∀ R ∈ F.X, IsPrincipalAt F.π R) → ∀ (W Wm : PointSpace Λ K)
    (I J : IdealSheaf Λ K), F.IsBlowupModel Wm → IsOpenSubspace W Wm → F.G.IsCoveredByHomogeneousCharts W → IsCoherentIdeal W I → F.G.IsHomogeneousIdeal W I →
    IsCosupportedIn W I (pullback F.X F.π) → IsCoherentIdeal W J → F.G.IsHomogeneousIdeal W J →
    IsOpenSubspace {R | R ∈ normalizedBlowup W I ∧ IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F) R ∧ IsPrincipalAt (pullback W J) R} (normalizedBlowup W I) ∧
      F.G.IsCoveredByHomogeneousCharts {R | R ∈ normalizedBlowup W I ∧ IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F) R ∧ IsPrincipalAt (pullback W J) R}

def UnitBallEqOfBlowupAgreement : Prop :=
  MonicPolynomialsHaveRoots Vp → ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j), F.p = p →
    BoundaryContainsParameters F t → (∀ R ∈ F.X, IsPrincipalAt F.π R) →
    ∀ (W W₀ Oc W' : PointSpace Λ K) (I' J'' Iw : IdealSheaf Λ K) (P : UntiltPoint Vp Λ K t),
    (∃ Wm, F.IsBlowupModel Wm ∧ IsOpenSubspace W Wm) → (∃ Wm, F.IsBlowupModel Wm ∧ IsOpenSubspace W₀ Wm) → IsOpenSubspace Oc W₀ →
    IsOpenSubspace Oc W → F.G.IsCoveredByHomogeneousCharts W → F.G.IsCoveredByHomogeneousCharts Oc → F.IsAdmissibleIdeal W J'' → F.IsAdmissibleIdeal W Iw → IsCoherentIdeal W₀ I' →
    dominatingPart (normalizedBlowup W J'') Oc = dominatingPart (normalizedBlowup W₀ I') Oc → (∀ R ∈ normalizedBlowup W₀ I', IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F) R) →
    IsOpenSubspace W' (normalizedBlowup W Iw) → F.G.IsCoveredByHomogeneousCharts W' → (∀ R ∈ W', IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F) R) →
    P ∈ boundaryPoints (Vp := Vp) (t := t) F W' → (∃ R ∈ Oc, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) →
    IsConstOnUnitBall F (normalizedBlowup W J'') W Iw P → IsConstOnUnitBall F (normalizedBlowup W Iw) W J'' P →
    ∀ Q, InUnitBall (frameBoundaryIdeal F) (normalizedBlowup W₀ I') P Q ↔ InUnitBall (frameBoundaryIdeal F) W' P Q

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogStepPreservation
