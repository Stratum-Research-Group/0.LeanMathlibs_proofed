import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelOverTower
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal)
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

def BlowupBallContainsScaledBall : Prop :=
  MonicPolynomialsHaveRoots Vp → UntiltFieldIsValued Vp → ∀ (V V' : PointSpace Λ K) (I : IdealSheaf Λ K), (∃ W, F.IsBlowupModel W ∧ IsOpenSubspace V W) →
    (∀ R ∈ V, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F) R) → IsCoherentIdeal V I → IsCosupportedIn V I (frameBoundaryIdeal F) → IsOpenSubspace V' (normalizedBlowup V I) →
    (∀ R ∈ V', IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F) R) →
    ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V', ∀ ρ : NNReal, ρ ≤ 1 →
      (∀ Q, InBall (p := p) (π := frameBoundaryIdeal F) (U := V) (AlgHom.id Λ K) P Q ρ true → Q ∈ boundaryPoints (Vp := Vp) (t := t) F V →
        untiltIdealNorm V I Q = untiltIdealNorm V I P) →
      ∀ r : NNReal, 0 < r → r ≤ 1 → ∀ Q,
        InBall (p := p) (π := frameBoundaryIdeal F) (U := V) (AlgHom.id Λ K) P Q (ρ * r) true →
        InBall (p := p) (π := frameBoundaryIdeal F) (U := V') (AlgHom.id Λ K) P Q r true

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
