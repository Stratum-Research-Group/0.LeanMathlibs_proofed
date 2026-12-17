import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ChartCenterSamePoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.IntrinsicChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.PrimeElementsInChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

def NearAndDistLeOfChartChangeAnyBase (k : Type u) [CommRing k] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime] (π : IdealSheaf k K)
    (U U₀ : PointSpace k K) (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (c₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U₀)
    (R : Subalgebra k K), R ∈ spec c.A → R ∈ spec c₀.A → (1 : K) ∉ π R →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O),
    MonicPolynomialsHaveRoots V →
  ∀ (j j' : c.S →+* WittVector p O) (j₀ j₀' : c₀.S →+* WittVector p O) (τ τ' : Fin c.n → O)
    (τ₀ τ₀' : Fin c₀.n → O),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V c.C j τ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V c.C j' τ' → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V c₀.C j₀ τ₀ →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V c₀.C j₀' τ₀' →
    IsCentredAt V c₀ j₀ R → IsSamePointOnFractions c c₀ j j₀ → IsSamePointOnFractions c c₀ j' j₀' →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V c₀.C j₀ j₀' → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c₀.C j₀ j₀' < 1 →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V c.C j j' ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c₀.C j₀ j₀'

def LogCoordIsUnitOrPrime (k : Type u) [CommRing k] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime] (π : IdealSheaf k K) (U : PointSpace k K)
    (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (R : Subalgebra k K), R ∈ spec c.A → ∀ i, c.C.α i ≠ 0 →
    IsUnitIn R ((c.xA i : c.A) : K) ∨ Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.PrimeFactorization.IsPrimeElementIn R ((c.xA i : c.A) : K)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
