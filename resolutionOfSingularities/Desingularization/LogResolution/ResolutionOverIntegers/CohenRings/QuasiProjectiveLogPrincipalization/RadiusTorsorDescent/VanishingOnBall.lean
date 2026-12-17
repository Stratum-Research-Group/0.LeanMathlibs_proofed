import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BallExpansionChartMap
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal LiesOver IsSncInvariantOpen)
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

def EqZeroOfVanishesOnBall : Prop :=
  Function.Injective (algebraMap Λ K) → MonicPolynomialsHaveRoots Vp →
  ∀ (V : PointSpace Λ K), IsSncInvariantOpen F V →
    ∀ (c : ZariskiChart p (frameBoundaryIdeal F) V) (jl : c.S →+* WittVector p O) (τ : Fin c.n → O)
      (J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)) (r : O) (s : c.S) (a : c.A),
      Ideal.Quotient.mk _ s = c.fch.ι a →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp c.C jl τ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap c.C jl J → r ≠ 0 →
      (∀ (ε : Fin c.n → O) (ψ : MvPowerSeries (Fin c.n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
        IsOpenUnitBallPoint Vp ε ψ → untiltNorm Vp (ψ (rescaleByTeichmuller r (J (c.C.definingEquation p)))) (ψ (rescaleByTeichmuller r (J s))) = 0) →
      a = 0
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
