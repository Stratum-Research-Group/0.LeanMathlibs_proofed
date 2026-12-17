import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BlowupBallShrinking
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.JacobianBound
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LogBlowupTower
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal)
universe u

namespace UnitBallUnderBlowup
section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

def InUnitBallOfConstNormOnBallOfSubset : Prop :=
  MonicPolynomialsHaveRoots Vp → UntiltFieldIsValued Vp → ∀ (V V' : PointSpace Λ K) (I : IdealSheaf Λ K), (∃ W, F.IsBlowupModel W ∧ IsOpenSubspace V W) →
    IsCoherentIdeal V I → IsCosupportedIn V I (frameBoundaryIdeal F) → V' ⊆ normalizedBlowup V I →
    ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V', ∀ ρ : NNReal, ρ ≤ 1 →
      (∀ Q, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := frameBoundaryIdeal F) (U := V) (AlgHom.id Λ K) P Q ρ true → Q ∈ boundaryPoints (Vp := Vp) (t := t) F V →
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V I Q = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V I P) →
      ∀ Q, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := frameBoundaryIdeal F) (U := V) (AlgHom.id Λ K) P Q ρ true → InUnitBall (frameBoundaryIdeal F) V' P Q
end
end UnitBallUnderBlowup
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
