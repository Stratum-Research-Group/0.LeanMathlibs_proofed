import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.UntiltNormConstantCoeff
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.BlowupChartRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.TeichmullerCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.BallRadiusFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TeichmullerFactorization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TeichmullerFactorization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent 
universe u

namespace TeichmullerMonomialForm
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TeichmullerFactorization

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TeichmullerMonomialForm.isBallPt_scale_and_radius_lt {n : ℕ} {ε₁ : Fin n → O} {ψ₁ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hψ : IsOpenUnitBallPoint Vp ε₁ ψ₁) {r : O} (hr : r ≠ 0) :
    IsOpenUnitBallPoint Vp (fun i => r * ε₁ i) (ψ₁.comp (DistinguishedPowerSeriesRescaling.scaleAlgHom r)) ∧ ballRadius Vp (fun i => r * ε₁ i) < Vp.v r := by
  have hρpos : 0 < Vp.v r := pos_iff_ne_zero.2 (fun h0 => hr (Vp.eq_zero r h0))
  have hlt : ∀ i, Vp.v (r * ε₁ i) < Vp.v r := by
    intro i
    rw [map_mul]
    exact mul_lt_of_lt_one_right hρpos (hψ.1 i)
  refine ⟨⟨fun i => lt_of_lt_of_le (hlt i) (Vp.le_one r), fun i => ?_⟩, ?_⟩
  · rw [AlgHom.comp_apply, DistinguishedPowerSeriesRescaling.scaleAlgHom_apply, DistinguishedPowerSeriesRescaling.rescaleByTeichmuller_X, map_mul, AlgHom.commutes, hψ.2 i,
      Algebra.algebraMap_self, RingHom.id_apply, map_mul]
  · rw [Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius, Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr (ne_of_gt hρpos))]
    exact fun i _ => hlt i

end

end TeichmullerMonomialForm
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
