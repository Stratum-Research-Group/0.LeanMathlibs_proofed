import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ChartGluing.ChartLiftGradedProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity NNReal

universe u

def LogLiftCompIsLift : Prop := ∀ (k K K' : Type u) [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (π : IdealSheaf k K) (U : PointSpace k K) (π' : IdealSheaf k K')
  (U' : PointSpace k K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) {m : ℕ}
  (t : Fin m → k) (c : ZariskiChart p π' U') (cB : ZariskiChart p π U) (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p cB.C c.C),
  (∀ (a : cB.A) (sB : cB.S), Ideal.Quotient.mk _ sB = cB.fch.ι a →
    ∃ a' : c.A, (a' : K') = algebraMap K K' (a : K) ∧ c.fch.ι a' = Ideal.Quotient.mk _ (L.Φ sB)) →
  ∀ (P : UntiltPoint Vp k K' t) (j : c.S →+* WittVector p O) (τ : Fin c.n → O), IsChartLift c (AlgHom.id k K') P j τ →
  ∃ τB : Fin cB.n → O, IsChartLift cB (IsScalarTower.toAlgHom k K K') P (j.comp L.Φ) τB ∧
    Vp.v (∏ i, τB i ^ cB.C.α i) = Vp.v (∏ i, τ i ^ c.C.α i)

def ConstantCoeffMemSpanMonomial : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (n : ℕ) (S : Type u) [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O) (τ : Fin n → O),
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C j τ → WittVector.constantCoeff (j (C.definingEquation p)) ∈ Ideal.span {∏ i, τ i ^ C.α i}

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
