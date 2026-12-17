import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.MonomialNormBound
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal)
universe u

namespace MonomialNormBound

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def MonomialNormLeSupOnBall : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O), MonicPolynomialsHaveRoots Vp → BoundedSeminormsArePullbacks Vp κ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : InvertibleBoundaryVariety Λ K j p t) (W V : PointSpace Λ K)
    (P : UntiltPoint Vp Λ K t) (R : Subalgebra Λ K) (C : LogCoordinates R (frameBoundaryIdeal F.toEquivariantBoundaryVariety R)), F.IsBlowupModel W → IsOpenSubspace V W →
    (∀ R ∈ V, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F.toEquivariantBoundaryVariety) R) → P ∈ boundaryPoints (Vp := Vp) (t := t) F.toEquivariantBoundaryVariety V → R ∈ V → IsCenter P R →
    IsPositiveOrthant C → ∀ f ∈ R, f ≠ 0 → ∀ a ∈ minimalElements (exponentUpperSet R C.boundaryEquation f),
      P.seminorm (monomial C.boundaryEquation a) ≤ sSup {x | ∃ Q, InUnitBall (frameBoundaryIdeal F.toEquivariantBoundaryVariety) V P Q ∧ IsCenter Q R ∧ x = Q.seminorm f}
end

end MonomialNormBound
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
