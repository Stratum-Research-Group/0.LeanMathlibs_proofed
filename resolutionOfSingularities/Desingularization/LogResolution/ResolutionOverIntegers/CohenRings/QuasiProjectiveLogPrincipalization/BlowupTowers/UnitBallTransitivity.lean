import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelOverTower
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal)
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (eqv : PointSpace Λ K → Prop)

def ClosedRadiusBallSubsetUnitBall : Prop :=
  MonicPolynomialsHaveRoots Vp → ∀ (V : PointSpace Λ K) (T : IdealSheaf Λ K) (r₀ : ℕ), WindowHypotheses (p := p) F eqv V T r₀ →
    ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, ∀ Q,
      InBall (p := p) (π := frameBoundaryIdeal F) (U := V) (AlgHom.id Λ K) P Q (untiltIdealNorm V T P).toNNReal false →
        InUnitBall (frameBoundaryIdeal F) V P Q

def UnitBallTrans : Prop :=
  MonicPolynomialsHaveRoots Vp → ∀ (V : PointSpace Λ K) (T : IdealSheaf Λ K) (r₀ : ℕ), WindowHypotheses (p := p) F eqv V T r₀ →
    ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, ∀ Q, InUnitBall (frameBoundaryIdeal F) V P Q → ∀ Q', InUnitBall (frameBoundaryIdeal F) V Q Q' →
      InUnitBall (frameBoundaryIdeal F) V P Q'

def UnitBallEqChartBallOne : Prop :=
  MonicPolynomialsHaveRoots Vp → ∀ W W₀ : PointSpace Λ K, IsOpenSubspace W W₀ → (∀ R ∈ W, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F) R) →
    ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F W, ∀ Q,
      (InUnitBall (frameBoundaryIdeal F) W P Q ↔ InBall (p := p) (π := frameBoundaryIdeal F) (U := W) (AlgHom.id Λ K) P Q 1 true)

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
