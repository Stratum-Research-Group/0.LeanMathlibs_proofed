import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorFrame
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LogBlowupTowerConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal IsSncDomain IsRadiusTorsorVariable radiusTorsor dominatingPart)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower (IsRegularSncLogBlowupStep)
universe u

namespace RadiusTorsorTower
section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (om : UntiltPointRel Vp Λ K t)
  (eqv : PointSpace Λ K → Prop) (κ : Type u) [Field κ] [CharP κ p]

def PrincipalAfterTowerOfLogSteps : Prop :=
  MonicPolynomialsHaveRoots Vp → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks Vp κ → StablePrincipalization.EquivarianceIsPreserved F om eqv → ∀ (V V' : ℕ → PointSpace Λ K) (I J mm : ℕ → IdealSheaf Λ K) (D : ℕ → ℕ)
    (T I₀ : IdealSheaf Λ K) (r₀ M L : ℕ), WindowHypotheses (p := p) F eqv (V 0) T r₀ → F.IsAdmissibleIdeal (V 0) I₀ →
    (∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F (V 0), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P ^ M ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) I₀ P) → r₀ * M + 1 ≤ L →
    (∀ i < L, StablePrincipalization.IsTowerLevel F om (V i) (V' i) (pullback (V 0) T) (pullback (V 0) I₀) (I i) (J i) (D i) ∧
      IsRegularSncLogBlowupStep F (V' i) (V (i + 1)) (mm i) ∧ ∀ R ∈ V (i + 1), IsPrincipalAt (pullback (V i) (J i)) R) →
    ∀ R ∈ V L, IsPrincipalAt (pullback (V 0) I₀) R

def UnitBallEqAfterLogStep : Prop :=
  MonicPolynomialsHaveRoots Vp → ∀ (V V' V'' : PointSpace Λ K) (T I₀ I J mm : IdealSheaf Λ K) (r₀ D : ℕ), WindowHypotheses (p := p) F eqv V T r₀ →
    F.IsAdmissibleIdeal V I₀ → StablePrincipalization.IsTowerLevel F om V V' T I₀ I J D → V' = normalizedBlowup V I → IsRegularSncLogBlowupStep F V' V'' mm →
    (∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, IsConstOnUnitBall F V V J P → IsConstOnUnitBall F V V I P) →
    ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V'', IsConstOnUnitBall F V V I₀ P →
      (∀ Q, InUnitBall (frameBoundaryIdeal F) V'' P Q ↔ InUnitBall (frameBoundaryIdeal F) V P Q) ∧ IsConstOnUnitBall F V'' V I₀ P
end
end RadiusTorsorTower
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
