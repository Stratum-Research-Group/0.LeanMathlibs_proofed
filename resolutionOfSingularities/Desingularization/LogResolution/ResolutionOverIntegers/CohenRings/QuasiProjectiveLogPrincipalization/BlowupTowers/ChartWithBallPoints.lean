import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.MonomialNormBoundOnBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StratumMonomialExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal)
universe u

namespace ChartWithBallPoints

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def ExistsChartWithBallPoints : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O), MonicPolynomialsHaveRoots Vp → BoundedSeminormsArePullbacks Vp κ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : InvertibleBoundaryVariety Λ K j p t) (W V : PointSpace Λ K)
    (P : UntiltPoint Vp Λ K t) (R : Subalgebra Λ K) (C : LogCoordinates R (frameBoundaryIdeal F.toEquivariantBoundaryVariety R)), F.IsBlowupModel W → IsOpenSubspace V W →
    (∀ R ∈ V, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F.toEquivariantBoundaryVariety) R) → P ∈ boundaryPoints (Vp := Vp) (t := t) F.toEquivariantBoundaryVariety V → R ∈ V → IsCenter P R →
    IsPositiveOrthant C →
    ∃ (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (frameBoundaryIdeal F.toEquivariantBoundaryVariety) V) (jj : c.S →+* WittVector p O) (τ : Fin c.n → O)
      (e : Fin C.r → Fin c.n),
      R ∈ spec c.A ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id Λ K) P jj τ ∧
      Function.Injective e ∧ (∀ l, e l ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.vanishingLogCoordinates Vp c.C τ) ∧
      (∀ i ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.vanishingLogCoordinates Vp c.C τ, ∃ l, e l = i) ∧
      (∀ l, ∃ w : K, IsUnitIn R w ∧ C.boundaryEquation l = w * ((c.xA (e l) : c.A) : K)) ∧
      ∀ (J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap c.C jj J →
        ∀ (ε : Fin c.n → O) (ψ : MvPowerSeries (Fin c.n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
          IsOpenUnitBallPoint Vp ε ψ → ∃ Q : UntiltPoint Vp Λ K t,
            Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id Λ K) Q (ψ.toRingHom.comp J) τ ∧
            InUnitBall (frameBoundaryIdeal F.toEquivariantBoundaryVariety) V P Q ∧ IsCenter Q R
end

end ChartWithBallPoints
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
