import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TorusTowerHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def ExistsMonomialFactorWithNormAtCenter : Prop :=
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
        ∀ x ∈ V L, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P x → ∃ μ f', μ ∈ boundaryMonoid (pullback F.X F.π) x ∧ f' ∈ x ∧
          pullback F.X If x = spanIn x {μ * f'} ∧
          ∀ Q : UntiltPoint Vp Λ K t, (Q = P ∨ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := frameBoundaryIdeal F) (U := V L) (AlgHom.id Λ K) P Q (1 : ℝ).toNNReal true) →
            Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) (pullback F.X If) Q = supIdealNormOnBall F (V L) (V 0) (pullback F.X If) P 1 true * Q.seminorm f'

def NotMemCoordinateIdealAddSqOfGrowthOne : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j)
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
    StandardUntiltHypotheses Λ p κ red s t φ F Vp → MonicPolynomialsHaveRoots Vp → ∀ (V : ℕ → PointSpace Λ K) (I J : ℕ → IdealSheaf Λ K) (D : ℕ → ℕ) (T If : IdealSheaf Λ K)
      (r₀ M L : ℕ), TorusTowerHypotheses (Vp := Vp) (t := t) F V I J D T If r₀ M L → 1 ≤ L →
      ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F (V L), ∀ x ∈ V L, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P x → ∀ f' ∈ x, P.seminorm f' = 0 →
        (∀ r : ℝ, 0 < r → r ≤ 1 → r ≤ sSup {y | ∃ Q : UntiltPoint Vp Λ K t,
          Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := frameBoundaryIdeal F) (U := V L) (AlgHom.id Λ K) P Q r.toNNReal true ∧ y = Q.seminorm f'}) →
        ∀ C : LogCoordinates x (pullback F.X F.π x), IsPositiveOrthant C →
          f' ∉ spanIn x ({g | ∃ a ∈ C.Q, a ≠ 0 ∧ g = ((∏ i, C.e i ^ a i : Kˣ) : K)} ∪
            {g | ∃ h ∈ nonUnitsIn x, ∃ h' ∈ nonUnitsIn x, g = h * h'})

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
