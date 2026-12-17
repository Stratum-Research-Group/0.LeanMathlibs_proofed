import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.OrderReductionOnFrames
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal)
universe u

namespace TorusTowerGrowth
section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

noncomputable def supIdealNormOnBall (W A : PointSpace Λ K) (g : IdealSheaf Λ K) (P : UntiltPoint Vp Λ K t) (r : ℝ) (b : Bool) : ℝ :=
  sSup {x | ∃ Q, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := frameBoundaryIdeal F) (U := W) (AlgHom.id Λ K) P Q r.toNNReal b ∧ x = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm A g Q}

def HasBallGrowth (W A : PointSpace Λ K) (g : IdealSheaf Λ K) (P : UntiltPoint Vp Λ K t) (c : ℝ) : Prop :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm A g P = 0 ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → c * r ≤ supIdealNormOnBall F W A g P r true

def TorusTowerHypotheses (V : ℕ → PointSpace Λ K) (I J : ℕ → IdealSheaf Λ K) (D : ℕ → ℕ) (T If : IdealSheaf Λ K) (r₀ M L : ℕ) : Prop :=
  WindowHypotheses (p := p) F (fun _ => True) (V 0) T r₀ ∧ IsCoherentIdeal F.X If ∧ F.G.IsHomogeneousIdeal F.X If ∧
    (∀ R ∈ F.X, ∃ f ∈ R, f ≠ 0 ∧ If R = spanIn R {f}) ∧
    ∀ i < L, IsTowerLevel F (fun _ _ : UntiltPoint Vp Λ K t => False) (V i) (V (i + 1)) (pullback (V 0) T)
      (pullback F.X (idealAdd If (idealPow F.π M))) (I i) (J i) (D i)

end
end TorusTowerGrowth

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def BallSubsetNextLevelBall : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j)
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
    StandardUntiltHypotheses Λ p κ red s t φ F Vp → MonicPolynomialsHaveRoots Vp → ∀ (V : ℕ → PointSpace Λ K) (I J : ℕ → IdealSheaf Λ K) (D : ℕ → ℕ) (T If : IdealSheaf Λ K)
      (r₀ M L : ℕ), TorusTowerHypotheses (Vp := Vp) (t := t) F V I J D T If r₀ M L →
      ∀ i < L, ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F (V (i + 1)), ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ Q,
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := frameBoundaryIdeal F) (U := V i) (AlgHom.id Λ K) P Q (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P * r).toNNReal true →
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := frameBoundaryIdeal F) (U := V (i + 1)) (AlgHom.id Λ K) P Q r.toNNReal true

def SchwarzBoundOnClosedBallsLtOne : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j)
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
    StandardUntiltHypotheses Λ p κ red s t φ F Vp → MonicPolynomialsHaveRoots Vp → ∀ (V : ℕ → PointSpace Λ K) (I J : ℕ → IdealSheaf Λ K) (D : ℕ → ℕ) (T If : IdealSheaf Λ K)
      (r₀ M L : ℕ), TorusTowerHypotheses (Vp := Vp) (t := t) F V I J D T If r₀ M L →
      ∀ i ≤ L, ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F (V i), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) (pullback F.X If) P = 0 →
        ∃ ℓ : ℝ, 0 ≤ ℓ ∧ HasBallGrowth F (V i) (V 0) (pullback F.X If) P ℓ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
          supIdealNormOnBall F (V i) (V 0) (pullback F.X If) P ρ false ≤
            max (ℓ * ρ) (supIdealNormOnBall F (V i) (V 0) (pullback F.X If) P 1 true * ρ ^ 2)

def SupNextLevelLeMax : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j)
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
    StandardUntiltHypotheses Λ p κ red s t φ F Vp → MonicPolynomialsHaveRoots Vp → ∀ (V : ℕ → PointSpace Λ K) (I J : ℕ → IdealSheaf Λ K) (D : ℕ → ℕ) (T If : IdealSheaf Λ K)
      (r₀ M L : ℕ), TorusTowerHypotheses (Vp := Vp) (t := t) F V I J D T If r₀ M L →
      ∀ i < L, ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F (V (i + 1)),
        (∀ R ∈ V (i + 1), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R → IsPrincipalAt (pullback (V i) (J i)) R) →
        supIdealNormOnBall F (V (i + 1)) (V 0) (pullback F.X If) P 1 true ≤
          max (supIdealNormOnBall F (V i) (V 0) (pullback F.X If) P (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P) false) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P ^ (r₀ * M))

def OrderAtOfTowerSupBounds : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j)
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
    StandardUntiltHypotheses Λ p κ red s t φ F Vp → MonicPolynomialsHaveRoots Vp → ∀ (V : ℕ → PointSpace Λ K) (I J : ℕ → IdealSheaf Λ K) (D : ℕ → ℕ) (T If : IdealSheaf Λ K)
      (r₀ M L : ℕ), TorusTowerHypotheses (Vp := Vp) (t := t) F V I J D T If r₀ M L → 1 ≤ L →
      ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F (V L), (∀ R ∈ V L, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R → IsPrincipalAt (pullback (V (L - 1)) (J (L - 1))) R) →
        HasBallGrowth F (V L) (V 0) (pullback F.X If) P (supIdealNormOnBall F (V L) (V 0) (pullback F.X If) P 1 true) →
        0 < supIdealNormOnBall F (V L) (V 0) (pullback F.X If) P 1 true →
        supIdealNormOnBall F (V (L - 1)) (V 0) (pullback F.X If) P (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P) false ≤
          supIdealNormOnBall F (V L) (V 0) (pullback F.X If) P 1 true →
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P ^ (r₀ * M) < supIdealNormOnBall F (V L) (V 0) (pullback F.X If) P 1 true →
        IsMonomialTimesVanishingParameterAt F (V L) If P

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
