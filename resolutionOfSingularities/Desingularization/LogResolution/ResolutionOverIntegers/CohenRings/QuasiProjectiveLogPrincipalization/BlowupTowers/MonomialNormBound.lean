import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelOverTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.CubeTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameDescentConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal)
universe u

namespace MonomialNormOnUnitBall

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def MonomialNormLeSupOnUnitBall : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O), MonicPolynomialsHaveRoots Vp → BoundedSeminormsArePullbacks Vp κ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : InvertibleBoundaryVariety Λ K j p t) (W V : PointSpace Λ K)
    (J : IdealSheaf Λ K) (P : UntiltPoint Vp Λ K t) (R : Subalgebra Λ K), F.IsBlowupModel W → IsOpenSubspace V W →
    (∀ R ∈ V, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F.toEquivariantBoundaryVariety) R) → F.IsAdmissibleIdeal F.X J → P ∈ boundaryPoints (Vp := Vp) (t := t) F.toEquivariantBoundaryVariety V → R ∈ V → IsCenter P R →
    ∃ T : Finset K, (↑T : Set K) ⊆ boundaryMonoid (frameBoundaryIdeal F.toEquivariantBoundaryVariety) R ∧ pullback F.X J R ⊆ spanIn R ↑T ∧
      ∀ m ∈ T, P.seminorm m ≤ sSup {x | ∃ Q, InUnitBall (frameBoundaryIdeal F.toEquivariantBoundaryVariety) V P Q ∧ x = untiltIdealNorm V (pullback F.X J) Q}
end

end MonomialNormOnUnitBall
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
