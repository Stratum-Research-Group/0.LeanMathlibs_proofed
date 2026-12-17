import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.JacobianBound
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal LiesOver IsSncInvariantOpen)
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {n₀ : ℕ} (t : Fin n₀ → Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

def BallIndependentOfChartOnSncOpen : Prop :=
  MonicPolynomialsHaveRoots Vp → ∀ V : PointSpace Λ K, IsSncInvariantOpen F V → ∀ (c : ZariskiChart p (frameBoundaryIdeal F) V) (P Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K t)
    (j : c.S →+* WittVector p O) (τ : Fin c.n → O) (r : NNReal) (strict : Bool),
    IsChartLift c (AlgHom.id Λ K) P j τ → r ≤ 1 → (strict = false → r < 1) →
    InBall (p := p) (π := frameBoundaryIdeal F) (U := V) (AlgHom.id Λ K) P Q r strict →
    ∃ (j' : c.S →+* WittVector p O) (τ' : Fin c.n → O), IsChartLift c (AlgHom.id Λ K) Q j' τ' ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp c.C j j' ∧
      (if strict then Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C j j' < r else Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C j j' ≤ r)

def LiftThroughLogLiftIsChartLift : Prop :=
  MonicPolynomialsHaveRoots Vp → ∀ V W : PointSpace Λ K, IsSncInvariantOpen F V → IsSncInvariantOpen F W → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.LiesOver W V →
    ∀ (c : ZariskiChart p (frameBoundaryIdeal F) V) (c' : ZariskiChart p (frameBoundaryIdeal F) W) (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c'.C), c.A ≤ c'.A →
      (∀ (a : K) (ha : a ∈ c.A) (ha' : a ∈ c'.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι ⟨a, ha⟩ →
        Ideal.Quotient.mk _ (L.Φ s) = c'.fch.ι ⟨a, ha'⟩) →
      ∀ (Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K t) (jQ : c.S →+* WittVector p O) (τQ : Fin c.n → O), IsChartLift c (AlgHom.id Λ K) Q jQ τQ →
        ∀ (jQ' : c'.S →+* WittVector p O) (τQ' : Fin c'.n → O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp c'.C jQ' τQ' →
          Ideal.span {jQ' (c'.C.definingEquation p)} = Ideal.span {jQ (c.C.definingEquation p)} →
          (∀ s, jQ' (L.Φ s) - jQ s ∈ Ideal.span {jQ (c.C.definingEquation p)}) →
          IsChartLift c' (AlgHom.id Λ K) Q jQ' τQ'

def InUnitBallOfInChartBall : Prop :=
  MonicPolynomialsHaveRoots Vp → ∀ W : PointSpace Λ K, IsSncInvariantOpen F W → ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F W, ∀ Q,
    InBall (p := p) (π := frameBoundaryIdeal F) (U := W) (AlgHom.id Λ K) P Q 1 true → _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.InUnitBall (frameBoundaryIdeal F) W P Q

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
