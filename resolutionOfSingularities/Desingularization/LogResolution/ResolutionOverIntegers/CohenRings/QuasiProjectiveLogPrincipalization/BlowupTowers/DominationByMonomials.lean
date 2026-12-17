import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TorusFrameHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal IsSncDomain IsRadiusTorsorVariable radiusTorsor dominatingPart)
universe u

variable (Λ : Type u) [CommRing Λ] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) {nt : ℕ} (t : Fin nt → Λ)

def DominatedByMonomialsOfConstOnUnitBallOfPrincipalBoundary : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j), F.p = p → BoundaryContainsParameters F t →
    (∀ R ∈ F.X, IsPrincipalAt F.π R) → ∀ (s J : IdealSheaf Λ K)
    (V : PointSpace Λ K) (w : LocalSeminorm Λ K) (P : UntiltPoint Vp Λ K t), F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X J → IsOpenSubspace V (normalizedBlowup F.X s) →
    (∀ R ∈ V, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F) R) → w ∈ F.normSphere → (∃ R ∈ V, w.IsCentredAt R) → P.LiesOver w → P ∈ boundaryPoints (Vp := Vp) (t := t) F V →
    IsConstOnUnitBall F V V (pullback F.X J) P → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsDominatedByMonomials F s J w

def NormalizedBlowupCompOnRadiusTorsor : Prop :=
  ∀ (K K₂ : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂]
    [Algebra K K₂] [IsScalarTower Λ K K₂] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j) (F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1)) (T : K₂) (r₀ : ℕ)
    (V : PointSpace Λ K) (m₀ mm : IdealSheaf Λ K₂), BoundaryContainsParameters F t → 0 < r₀ → IsRadiusTorsorVariable F F₂ T r₀ → (∀ R ∈ F.X, IsPrincipalAt F.π R) →
    IsSncDomain F (fun _ => True) V →
    IsCoherentIdeal (radiusTorsor F V r₀ T) m₀ → F₂.G.IsHomogeneousIdeal (radiusTorsor F V r₀ T) m₀ → (∀ R ∈ radiusTorsor F V r₀ T, IsMonomialIdealAt (frameBoundaryIdeal F₂) m₀ R) →
    (∀ R ∈ normalizedBlowup (radiusTorsor F V r₀ T) m₀, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F₂) R) →
    IsCoherentIdeal (normalizedBlowup (radiusTorsor F V r₀ T) m₀) mm → F₂.G.IsHomogeneousIdeal (normalizedBlowup (radiusTorsor F V r₀ T) m₀) mm →
    (∀ R ∈ normalizedBlowup (radiusTorsor F V r₀ T) m₀, IsMonomialIdealAt (frameBoundaryIdeal F₂) mm R) →
    ∃ m'', IsCoherentIdeal (radiusTorsor F V r₀ T) m'' ∧ F₂.G.IsHomogeneousIdeal (radiusTorsor F V r₀ T) m'' ∧
      (∀ R ∈ radiusTorsor F V r₀ T, IsMonomialIdealAt (frameBoundaryIdeal F₂) m'' R) ∧ normalizedBlowup (radiusTorsor F V r₀ T) m'' = normalizedBlowup (normalizedBlowup (radiusTorsor F V r₀ T) m₀) mm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses
