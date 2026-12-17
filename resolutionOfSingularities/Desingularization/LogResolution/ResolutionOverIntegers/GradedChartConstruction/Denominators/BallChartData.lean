import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedNaturalPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTauData
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.ThetaReduction
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedLocalTau
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.IntegralClosureDenominators
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.QuotientLiftAndChartBall
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallTransportProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions NNReal

universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def chartPolynomialMap {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'} {V : PointSpace k K'} {R : Subalgebra k K'}
    (D : GradedChartAt p F₀ X' V R) : MvPolynomial (Fin l) D.cB.S →+* D.c.S :=
  MvPolynomial.eval₂Hom D.B.L.Φ D.B.v

noncomputable def ballMap {nB l : ℕ} {SB : Type u} [CommRing SB]
    (ιB : SB →+* MvPowerSeries (Fin (nB + l)) (WittVector p O)) (g : Fin l → WittVector p O) :
    MvPolynomial (Fin l) SB →+* MvPowerSeries (Fin (nB + l)) (WittVector p O) :=
  MvPolynomial.eval₂Hom ιB (fun a => MvPowerSeries.C (g a) * (1 + MvPowerSeries.X (Fin.natAdd nB a)))

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

structure BallChartData {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'} {V : PointSpace k K'} {R : Subalgebra k K'}
    (D : GradedChartAt p F₀ X' V R) (Vp : PerfectCompleteValuation p O) (N : ℕ) (j₁ : D.c.S →+* WittVector p O) (τ₁ : Fin D.c.n → O) where
  τB : Fin D.cB.n → O
  ρ : O
  ιB : D.cB.S →+* MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O)
  h : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O)
  s0 : MvPolynomial (Fin l) D.cB.S
  a0 : O
  r : ℕ
  gen : Fin r → D.c.S
  num : Fin r → MvPolynomial (Fin l) D.cB.S
  numx : Fin D.c.n → MvPolynomial (Fin l) D.cB.S
  isPointLift_base : IsPointLift Vp D.cB.C (j₁.comp D.B.L.Φ) τB
  hπB : Vp.v (∏ i, τB i ^ D.cB.C.α i) = Vp.v (∏ i, τ₁ i ^ D.c.C.α i)
  hρ : Vp.v ρ = Vp.v (∏ i, τ₁ i ^ D.c.C.α i) ^ N
  map_equation : ιB (D.cB.C.equation p) = distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h
  hcc : ∀ s, MvPowerSeries.constantCoeff (ιB s) = j₁ (D.B.L.Φ s)
  ht : ∀ i, ιB (D.cB.C.coord i) = MvPowerSeries.C (j₁ (D.B.L.Φ (D.cB.C.coord i))) +
    MvPowerSeries.C (j₁ (D.B.L.Φ (D.cB.C.logCoordOrOne i)) * WittVector.teichmuller p ρ) * MvPowerSeries.X (Fin.castAdd l i)
  hker : ∀ x, D.c.σ (chartPolynomialMap D x) = 0 →
    ballMap ιB (fun a => j₁ (D.B.v a)) x ∈ Ideal.span {distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h}
  hA0 : IsIntegrallyClosedIn k (Algebra.adjoin k (Set.range fun x => ((D.c.σ (chartPolynomialMap D x) : D.c.A) : K')))
  hA0f : ∀ x : K', ∃ a b : MvPolynomial (Fin l) D.cB.S, (D.c.σ (chartPolynomialMap D b) : K') ≠ 0 ∧
    x = (D.c.σ (chartPolynomialMap D a) : K') / (D.c.σ (chartPolynomialMap D b) : K')
  hs0 : (D.c.σ (chartPolynomialMap D s0) : K') ≠ 0
  ha0 : a0 ≠ 0
  hs0n : ∀ (ε : Fin (D.cB.n + l) → O) ψ, IsOpenUnitBallPoint Vp ε ψ →
    untiltNorm Vp (ψ (distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h)) (ψ (ballMap ιB (fun a => j₁ (D.B.v a)) s0)) = Vp.v a0
  subalgebra_eq_adjoin_generator : (D.c.A : Subalgebra k K') = Algebra.adjoin k (Set.range fun i => ((D.c.σ (gen i) : D.c.A) : K'))
  hnum : ∀ i, ((D.c.σ (gen i) : D.c.A) : K') * (D.c.σ (chartPolynomialMap D s0) : K') = (D.c.σ (chartPolynomialMap D (num i)) : K')
  hbd : ∀ i (ε : Fin (D.cB.n + l) → O) ψ, IsOpenUnitBallPoint Vp ε ψ →
    untiltNorm Vp (ψ (distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h)) (ψ (ballMap ιB (fun a => j₁ (D.B.v a)) (num i))) ≤ Vp.v a0
  hx : ∀ i ∈ D.c.C.xs, ((D.c.σ (D.c.C.coord i) : D.c.A) : K') * (D.c.σ (chartPolynomialMap D s0) : K') = (D.c.σ (chartPolynomialMap D (numx i)) : K') ∧
    ∀ (ε : Fin (D.cB.n + l) → O) ψ, IsOpenUnitBallPoint Vp ε ψ →
      untiltNorm Vp (ψ (distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h)) (ψ (ballMap ιB (fun a => j₁ (D.B.v a)) (numx i))) =
        Vp.v (τ₁ i) * Vp.v a0
end

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
