import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelOverTower
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal)
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} (t : Fin m → Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (om : UntiltPointRel Vp Λ K t)
  (eqv : PointSpace Λ K → Prop)

def MemOwnClosedRadiusBall : Prop :=
  MonicPolynomialsHaveRoots Vp → ∀ (V : PointSpace Λ K) (T : IdealSheaf Λ K) (r₀ : ℕ), WindowHypotheses (p := p) F eqv V T r₀ →
    ∀ Q ∈ boundaryPoints (Vp := Vp) (t := t) F V,
      InBall (p := p) (π := frameBoundaryIdeal F) (U := V) (AlgHom.id Λ K) Q Q (untiltIdealNorm V T Q).toNNReal false

def ExistsTubePointSameAdmissibleNormsOnBlowup : Prop :=
  MonicPolynomialsHaveRoots Vp → ∀ (V V' : PointSpace Λ K) (T I : IdealSheaf Λ K) (r₀ : ℕ), WindowHypotheses (p := p) F eqv V T r₀ →
    IsMonomialRadiusStable F om V T V I → IsOpenSubspace V' (normalizedBlowup V I) → (∀ R ∈ V', IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F) R) →
    ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V', ∀ Q, InUnitBall (frameBoundaryIdeal F) V' P Q →
      ∃ Q' ∈ boundaryPoints (Vp := Vp) (t := t) F V', InUnitBall (frameBoundaryIdeal F) V' P Q' ∧
        ∀ J : IdealSheaf Λ K, F.IsAdmissibleIdeal V J → untiltIdealNorm V J Q' = untiltIdealNorm V J Q

def NormConstOnUnitBallOfPrincipal : Prop :=
  MonicPolynomialsHaveRoots Vp → ∀ (V V' : PointSpace Λ K) (T I J : IdealSheaf Λ K) (r₀ : ℕ), WindowHypotheses (p := p) F eqv V T r₀ →
    IsMonomialRadiusStable F om V T V I → IsOpenSubspace V' (normalizedBlowup V I) → (∀ R ∈ V', IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F) R) → F.IsAdmissibleIdeal V J →
    ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V', (∀ R ∈ V', IsCenter P R → IsPrincipalAt (pullback V J) R) →
      ∀ Q ∈ boundaryPoints (Vp := Vp) (t := t) F V', InUnitBall (frameBoundaryIdeal F) V' P Q → untiltIdealNorm V J Q = untiltIdealNorm V J P

def SchwarzLemmaOnRadiusBall : Prop :=
  MonicPolynomialsHaveRoots Vp → ∀ (V : PointSpace Λ K) (T I₀ : IdealSheaf Λ K) (r₀ : ℕ), WindowHypotheses (p := p) F eqv V T r₀ → F.IsAdmissibleIdeal V I₀ →
    ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, ∀ Q,
      InBall (p := p) (π := frameBoundaryIdeal F) (U := V) (AlgHom.id Λ K) P Q (untiltIdealNorm V T P).toNNReal false →
      untiltIdealNorm V I₀ Q ≤ max (untiltIdealNorm V I₀ P)
        (untiltIdealNorm V T P * sSup {x | ∃ Q', InUnitBall (frameBoundaryIdeal F) V P Q' ∧ x = untiltIdealNorm V I₀ Q'})

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
