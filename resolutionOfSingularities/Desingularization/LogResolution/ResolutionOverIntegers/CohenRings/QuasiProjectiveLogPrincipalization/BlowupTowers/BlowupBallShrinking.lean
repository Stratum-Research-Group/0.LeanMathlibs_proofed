import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelOverTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal)
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

def InUnitBallOfConstNormOnBall : Prop :=
  MonicPolynomialsHaveRoots Vp → UntiltFieldIsValued Vp → ∀ (V V' : PointSpace Λ K) (I : IdealSheaf Λ K), (∃ W, F.IsBlowupModel W ∧ IsOpenSubspace V W) →
    (∀ R ∈ V, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F) R) → IsCoherentIdeal V I → IsCosupportedIn V I (frameBoundaryIdeal F) → IsOpenSubspace V' (normalizedBlowup V I) →
    (∀ R ∈ V', IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F) R) →
    ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V', ∀ ρ : NNReal, ρ ≤ 1 →
      (∀ Q, InBall (p := p) (π := frameBoundaryIdeal F) (U := V) (AlgHom.id Λ K) P Q ρ true → Q ∈ boundaryPoints (Vp := Vp) (t := t) F V →
        untiltIdealNorm V I Q = untiltIdealNorm V I P) →
      ∀ Q, InBall (p := p) (π := frameBoundaryIdeal F) (U := V) (AlgHom.id Λ K) P Q ρ true → InUnitBall (frameBoundaryIdeal F) V' P Q

def BlowupBallSubsetBallBelowOne : Prop :=
  MonicPolynomialsHaveRoots Vp → UntiltFieldIsValued Vp → ∀ (V V' : PointSpace Λ K) (I : IdealSheaf Λ K), (∃ W, F.IsBlowupModel W ∧ IsOpenSubspace V W) →
    (∀ R ∈ V, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F) R) → IsCoherentIdeal V I → IsOpenSubspace V' (normalizedBlowup V I) → (∀ R ∈ V', IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F) R) →
    ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V', ∀ Q (r : NNReal) (b : Bool), r ≤ 1 → (b = false → r < 1) →
      InBall (p := p) (π := frameBoundaryIdeal F) (U := V') (AlgHom.id Λ K) P Q r b →
      InBall (p := p) (π := frameBoundaryIdeal F) (U := V) (AlgHom.id Λ K) P Q r b

def ExistsLogLiftChartPair : Prop :=
  MonicPolynomialsHaveRoots Vp → UntiltFieldIsValued Vp → ∀ (V V' : PointSpace Λ K) (I : IdealSheaf Λ K), (∃ W, F.IsBlowupModel W ∧ IsOpenSubspace V W) →
    (∀ R ∈ V, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F) R) → IsCoherentIdeal V I → IsOpenSubspace V' (normalizedBlowup V I) → (∀ R ∈ V', IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F) R) →
    ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V', ∀ (c' : ZariskiChart p (frameBoundaryIdeal F) V') (j' : c'.S →+* WittVector p O) (τ' : Fin c'.n → O),
      IsChartLift c' (AlgHom.id Λ K) P j' τ' →
      ∃ (c : ZariskiChart p (frameBoundaryIdeal F) V) (c'' : ZariskiChart p (frameBoundaryIdeal F) V') (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c''.C)
        (j'' : c''.S →+* WittVector p O) (τ'' : Fin c''.n → O) (hle : c.A ≤ c''.A),
        (∀ (a : c.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι a →
          Ideal.Quotient.mk _ (L.Φ s) = c''.fch.ι (Subalgebra.inclusion hle a)) ∧
          IsChartLift c'' (AlgHom.id Λ K) P j'' τ''

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
