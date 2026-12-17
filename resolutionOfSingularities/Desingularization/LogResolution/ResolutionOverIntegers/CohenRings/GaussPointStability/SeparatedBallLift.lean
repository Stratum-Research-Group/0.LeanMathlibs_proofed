import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.BallLiftNearness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SeparatedSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] (p : ℕ) [Fact p.Prime]
  (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O) {m : ℕ} {t : Fin m → k},
  MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (π : IdealSheaf k K) (U : PointSpace k K), IsSeparatedSpace U → ∀ (ι : K →ₐ[k] K') (c : ZariskiChart p π U) (P Q : UntiltPoint V k K' t)
    (j : c.S →+* WittVector p O) (τ : Fin c.n → O) (r : NNReal) (strict : Bool),
    IsChartLift c ι P j τ → r ≤ 1 → (strict = false → r < 1) →
    InBall (p := p) (π := π) (U := U) ι P Q r strict →
    ∃ (j' : c.S →+* WittVector p O) (τ' : Fin c.n → O), IsChartLift c ι Q j' τ' ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V c.C j j' ∧
      (if strict then Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' < r else Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' ≤ r)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall
