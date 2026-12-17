import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.ChartReadingBallPoints
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)

universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def ExistsChartReadingBallPointOfMonomialBase : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (V : PointSpace Λ K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  StandardPointConstructionHyp Λ p κ K K' F₀ N X' V O Vp →
  ∀ R (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R), IsMonomialBaseLift D.B → ∀ (P₁ : UntiltPoint Vp Λ K' t) (j₁ : D.c.S →+* WittVector p O) (τ₁ : Fin D.c.n → O)
    (τB : Fin D.cB.n → O) (ρ : O) (ιB : D.cB.S →+* MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O)) (h : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O)),
    P₁ ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.c (AlgHom.id Λ K') P₁ j₁ τ₁ → IsLift Vp D.cB.C (j₁.comp D.B.L.Φ) τB →
    Vp.v (∏ i, τB i ^ D.cB.C.α i) = Vp.v (∏ i, τ₁ i ^ D.c.C.α i) →
    Vp.v ρ = Vp.v (∏ i, τ₁ i ^ D.c.C.α i) ^ N →
    ιB (D.cB.C.definingEquation p) = distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h → (∀ s, MvPowerSeries.constantCoeff (ιB s) = j₁ (D.B.L.Φ s)) →
    (∀ i, ιB (D.cB.C.coord i) = MvPowerSeries.C (j₁ (D.B.L.Φ (D.cB.C.coord i))) +
        MvPowerSeries.C (j₁ (D.B.L.Φ (D.cB.C.logFactor i)) * WittVector.teichmuller p ρ) *
          MvPowerSeries.X (Fin.castAdd l i)) →
    ∀ (ε : Fin (D.cB.n + l) → O) (ψ : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O) →ₐ[WittVector p O] WittVector p O), IsOpenUnitBallPoint Vp ε ψ →
      ∃ (A : Subalgebra Λ K') (θ : A →+* UntiltRing Vp (ψ (distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h))),
        Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ spec A ⊆ X'.F.X ∧
        (∀ (a : D.cB.A) (sB : D.cB.S), Ideal.Quotient.mk _ sB = D.cB.fch.ι a →
          ∃ hs : algebraMap K K' (a : K) ∈ A, θ ⟨_, hs⟩ = Ideal.Quotient.mk _ (ψ (ιB sB))) ∧
        ∀ a, ∃ ha : X'.v a ∈ A, θ ⟨_, ha⟩ = Ideal.Quotient.mk _
          (ψ (MvPowerSeries.C (j₁ (D.B.v a)) * (1 + MvPowerSeries.X (Fin.natAdd D.cB.n a))))
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
