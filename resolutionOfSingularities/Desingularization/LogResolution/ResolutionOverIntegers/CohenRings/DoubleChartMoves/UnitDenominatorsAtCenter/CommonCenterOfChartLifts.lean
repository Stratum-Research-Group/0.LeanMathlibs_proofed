import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.GradedLocalExpansionData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ReductionModPMonomial
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartPointExtension

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal

def ExistsCenterInBothChartsOfChartLifts (Λ : Type u) [CommRing Λ] : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] (red : Λ →+* κ) {m : ℕ}
  (t : Fin m → Λ) (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ}
  (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace Λ K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O), 1 ≤ N → F₀.p = p → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀.toEquivariantBoundaryVariety (some N) →
  ExistsWittBase p red t → MonicPolynomialsHaveRoots Vp → StandingHypotheses p F₀ X' V Vp N →
  ∀ (r₁ r₂ : ℕ) (R₁ R₂ : Subalgebra Λ K') (D₁ : GradedLocalExpansionDataAt p F₀ N X' V Vp r₁ R₁) (D₂ : GradedLocalExpansionDataAt p F₀ N X' V Vp r₂ R₂)
    (P : UntiltPoint Vp Λ K' t) (j₁ : D₁.c.S →+* WittVector p O) (τ₁ : Fin D₁.c.n → O) (j₂ : D₂.c.S →+* WittVector p O)
    (τ₂ : Fin D₂.c.n → O), P ∈ untiltTube X'.F V → IsChartLift D₁.c (AlgHom.id Λ K') P j₁ τ₁ →
    IsChartLift D₂.c (AlgHom.id Λ K') P j₂ τ₂ →
    ∃ R : Subalgebra Λ K', R ∈ spec D₁.c.A ∧ R ∈ spec D₂.c.A ∧ (1 : K') ∉ pullback X'.F.X X'.F.π R ∧
      ∀ (a : D₁.c.A) (s : D₁.c.S), Ideal.Quotient.mk _ s = D₁.c.fch.ι a → IsUnitIn R (a : K') →
        Vp.v (WittVector.constantCoeff (j₁ s)) = 1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartPointExtension
