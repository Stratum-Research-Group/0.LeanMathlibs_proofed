import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.PolydiscPoints
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm
universe u

def EqZeroOfUnitMulEqZeroInCompletion (k : Type u) [CommRing k] : Prop :=
  IsNoetherianRing k → ∀ (K : Type u) [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : PerfectCompleteValuation p O) (π : IdealSheaf k K) (U : PointSpace k K) (c : ZariskiChart p π U)
    (j : c.S →+* WittVector p O) (τ : Fin c.n → O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V c.C j τ →
    ∀ (a : c.A) (t : c.S), ¬ V.v (WittVector.constantCoeff (j t)) < 1 →
      Ideal.Quotient.mk _ t * c.fch.ι a = 0 → a = 0

def PointExtendsToCompletedChart (k : Type u) [CommRing k] : Prop :=
  ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K'] [IsScalarTower k K K']
    (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
    {m : ℕ} (t : Fin m → k) (π : IdealSheaf k K) (U : PointSpace k K) (c : ZariskiChart p π U) (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t),
    (∀ a ∈ c.A, algebraMap K K' a ∈ P.R ∧ P.seminorm (algebraMap K K' a) ≤ 1) →
    P.seminorm (algebraMap K K' ((∏ i, c.xA i ^ c.C.α i : c.A) : K)) < 1 →
    ∃ η : c.S →+* UntiltRing V P.ξ, η (c.C.definingEquation p) = 0 ∧ ∀ (a : c.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι a →
      ∃ h : algebraMap K K' (a : K) ∈ P.R, algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (η s) = P.η ⟨_, h⟩

def EvalParameterNormLtOne (k : Type u) [CommRing k] : Prop :=
  ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K'] [IsScalarTower k K K']
    (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
    {m : ℕ} (t : Fin m → k) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N l : ℕ) (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K')
    (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t) (S : PolydiscData V F₀.toEquivariantBoundaryVariety N X' P) (q : PolydiscPoint p O S.c.n l), IsOpenUnitBallPoint V q.1 q.2.1 →
    ∀ ξ : WittVector p O, IsDistinguished V ξ → q.2.1 (distinguishedPowerSeries S.tiltUniformizer S.h) ∈ Ideal.span {ξ} →
    ∀ e : laurentSubalgebra (k := k) S.c X'.v →+* UntiltField V ξ, IsEvalAt V S.c S.J S.vb X'.v q ξ e →
    ∀ i, untiltFieldNorm V ξ (e (algebraMap k (laurentSubalgebra (k := k) S.c X'.v) (t i))) < 1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
