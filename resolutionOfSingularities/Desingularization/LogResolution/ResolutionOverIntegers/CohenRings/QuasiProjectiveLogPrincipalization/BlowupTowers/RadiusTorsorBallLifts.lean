import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.OrderReductionOnFrames
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RadiusTorsor
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal IsSncDomain IsRadiusTorsorVariable radiusTorsor)
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def BallLiftsToRadiusTorsor : Prop :=
  ∀ (K K₂ : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂]
    [Algebra K K₂] [IsScalarTower Λ K K₂] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j) (F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1))
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
    StandardUntiltHypotheses Λ p κ red s t φ F₂ Vp → MonicPolynomialsHaveRoots Vp →
    ∀ (V : PointSpace Λ K) (T : K₂) (r₀ : ℕ) (mm : IdealSheaf Λ K₂) (P : UntiltPoint Vp Λ K t) (P' : UntiltPoint Vp Λ K₂ t),
    IsSncDomain F (fun _ => True) V → (∀ R ∈ F.X, IsPrincipalAt F.π R) → 0 < r₀ → IsRadiusTorsorVariable F F₂ T r₀ →
    IsCoherentIdeal (radiusTorsor F V r₀ T) mm → F₂.G.IsHomogeneousIdeal (radiusTorsor F V r₀ T) mm →
    (∀ R ∈ radiusTorsor F V r₀ T, IsMonomialIdealAt (frameBoundaryIdeal F₂) mm R) →
    (∀ R ∈ normalizedBlowup (radiusTorsor F V r₀ T) mm, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F₂) R) →
    P ∈ boundaryPoints F V → UntiltRestrictsTo (IsScalarTower.toAlgHom Λ K K₂) P' P →
    P' ∈ boundaryPoints F₂ (normalizedBlowup (radiusTorsor F V r₀ T) mm) → P'.seminorm T ^ r₀ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P →
    ∀ (r : ℝ) (Q : UntiltPoint Vp Λ K t), 0 < r → r ≤ 1 →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := frameBoundaryIdeal F) (U := V) (AlgHom.id Λ K) P Q r.toNNReal true →
      ∃ Q' : UntiltPoint Vp Λ K₂ t, UntiltRestrictsTo (IsScalarTower.toAlgHom Λ K K₂) Q' Q ∧
        (∃ R ∈ normalizedBlowup (radiusTorsor F V r₀ T) mm, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q' R) ∧
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := frameBoundaryIdeal F₂) (U := normalizedBlowup (radiusTorsor F V r₀ T) mm) (AlgHom.id Λ K₂) P' Q' r.toNNReal true

def IdealNormEqOnRadiusTorsor : Prop :=
  ∀ (K K₂ : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂]
    [Algebra K K₂] [IsScalarTower Λ K K₂] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j) (F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1))
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
    StandardUntiltHypotheses Λ p κ red s t φ F₂ Vp →
    ∀ (V : PointSpace Λ K) (T : K₂) (r₀ : ℕ) (mm : IdealSheaf Λ K₂) (If : IdealSheaf Λ K) (Q : UntiltPoint Vp Λ K t) (Q' : UntiltPoint Vp Λ K₂ t),
    IsSncDomain F (fun _ => True) V → (∀ R ∈ F.X, IsPrincipalAt F.π R) → 0 < r₀ → IsRadiusTorsorVariable F F₂ T r₀ →
    IsCoherentIdeal (radiusTorsor F V r₀ T) mm → F₂.G.IsHomogeneousIdeal (radiusTorsor F V r₀ T) mm →
    (∀ R ∈ radiusTorsor F V r₀ T, IsMonomialIdealAt (frameBoundaryIdeal F₂) mm R) →
    (∀ R ∈ normalizedBlowup (radiusTorsor F V r₀ T) mm, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F₂) R) → IsCoherentIdeal F.X If →
    UntiltRestrictsTo (IsScalarTower.toAlgHom Λ K K₂) Q' Q → (∃ R ∈ normalizedBlowup (radiusTorsor F V r₀ T) mm, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q' R) →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (normalizedBlowup (radiusTorsor F V r₀ T) mm) (pullToExtension F.X If) Q' = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V (pullback F.X If) Q

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
