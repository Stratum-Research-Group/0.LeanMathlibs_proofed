import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ChartCenterSamePoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm.ChartDistanceIndependent (k : Type u) [CommRing k] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime] (π : IdealSheaf k K)
    (U U₀ : PointSpace k K) (c : ZariskiChart p π U) (c₀ : ZariskiChart p π U₀)
    (R : Subalgebra k K), R ∈ spec c.A → R ∈ spec c₀.A → (1 : K) ∉ π R →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O),
    MonicPolynomialsHaveRoots V →
  ∀ (j j' : c.S →+* WittVector p O) (j₀ j₀' : c₀.S →+* WittVector p O) (τ τ' : Fin c.n → O)
    (τ₀ τ₀' : Fin c₀.n → O),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V c.C j τ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V c.C j' τ' → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V c₀.C j₀ τ₀ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V c₀.C j₀' τ₀' →
    IsCentredAt V c j R → IsCentredAt V c₀ j₀ R → IsSamePointOnFractions c c₀ j j₀ → IsSamePointOnFractions c c₀ j' j₀' →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V c₀.C j₀ j₀' → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c₀.C j₀ j₀' < 1 →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V c.C j j' ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c₀.C j₀ j₀'

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm
