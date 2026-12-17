import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelOverTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal dominatingPart)
universe u

namespace CommonStableModel
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def BallAgreesOnCommonOpen : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O]
    [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) (j : ℕ) (F : EquivariantBoundaryVariety Λ K j)
    (eqv : PointSpace Λ K → Prop), F.p = p → BoundaryContainsParameters F t → MonicPolynomialsHaveRoots Vp →
    ∀ (V V' O' : PointSpace Λ K) (T : IdealSheaf Λ K) (r₀ : ℕ), WindowHypotheses (p := p) F eqv V T r₀ → WindowHypotheses (p := p) F eqv V' T r₀ →
      IsOpenSubspace O' V → IsOpenSubspace O' V' → ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F O', ∀ (Q : UntiltPoint Vp Λ K t) (b : Bool),
        InBall (p := p) (π := frameBoundaryIdeal F) (U := V) (AlgHom.id Λ K) P Q (untiltIdealNorm V T P).toNNReal b →
        (∃ R ∈ O', IsCenter P R ∧ IsCenter Q R) ∧
          InBall (p := p) (π := frameBoundaryIdeal F) (U := V') (AlgHom.id Λ K) P Q (untiltIdealNorm V' T P).toNNReal b

def NormalizedBlowupsAgreeOfNormPowEq : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O]
    [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) (j : ℕ) (F : EquivariantBoundaryVariety Λ K j),
    TubeCoveredByUntiltPoints Vp t F → ∀ (W₀ W₁ V₀ V₁ O' : PointSpace Λ K) (I J : IdealSheaf Λ K) (D : ℕ), F.IsBlowupModel W₀ → F.IsBlowupModel W₁ →
      IsOpenSubspace V₀ W₀ → IsOpenSubspace V₁ W₁ → IsOpenSubspace O' V₀ → IsOpenSubspace O' V₁ → IsCoherentIdeal V₀ I → IsCoherentIdeal V₁ J →
      IsCosupportedIn V₀ I (frameBoundaryIdeal F) → IsCosupportedIn V₁ J (frameBoundaryIdeal F) → 1 ≤ D →
      (∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F O', untiltIdealNorm V₁ J P = untiltIdealNorm V₀ I P ^ D) →
      dominatingPart (normalizedBlowup V₁ J) O' = dominatingPart (normalizedBlowup V₀ I) O'

def IsPrincipalAtOfNormPowEq : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O]
    [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) (j : ℕ) (F : EquivariantBoundaryVariety Λ K j),
    TubeCoveredByUntiltPoints Vp t F → ∀ (W₀ W₁ W₂ V₀ V₁ O' A : PointSpace Λ K) (J₀ J₁ : IdealSheaf Λ K) (D₀ D₁ : ℕ) (R : Subalgebra Λ K),
      F.IsBlowupModel W₀ → F.IsBlowupModel W₁ → F.IsBlowupModel W₂ → IsOpenSubspace V₀ W₀ → IsOpenSubspace V₁ W₁ → IsOpenSubspace O' V₀ →
      IsOpenSubspace O' V₁ → IsOpenSubspace A W₂ → (∀ R' ∈ A, ∃ R₀ ∈ O', Dominates R' R₀) → IsCoherentIdeal V₀ J₀ → IsCoherentIdeal V₁ J₁ →
      IsCosupportedIn V₀ J₀ (frameBoundaryIdeal F) → IsCosupportedIn V₁ J₁ (frameBoundaryIdeal F) → 1 ≤ D₀ → 1 ≤ D₁ → R ∈ A →
      IsPrincipalAt (pullback V₀ J₀) R →
      (∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F O', IsCenter P R → untiltIdealNorm V₁ J₁ P ^ D₀ = untiltIdealNorm V₀ J₀ P ^ D₁) →
      IsPrincipalAt (pullback V₁ J₁) R

end CommonStableModel
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
