import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.UntiltNormConstantCoeff
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LogChartOfLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.DistinguishedPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.ChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.PowerMatchedWindowDictionary
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.GaussNormOfMoves
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltPointLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverBaseCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ChartLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularLocusAndIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormLaurent
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.UnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.NormLtOneIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

namespace TeichmullerFactorization

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O}

theorem exists_eq_mul_of_ballRadius_lt {n : ℕ} {ε : Fin n → O} {r : O} (hr : r ≠ 0) (h : ballRadius Vp ε < Vp.v r) :
    ∃ ε₁ : Fin n → O, (∀ i, Vp.v (ε₁ i) < 1) ∧ ∀ i, ε i = r * ε₁ i := by
  have hi : ∀ i, Vp.v (ε i) < Vp.v r := fun i =>
    lt_of_le_of_lt (Finset.le_sup (f := fun i => Vp.v (ε i)) (Finset.mem_univ i)) h
  have hd : ∀ i, r ∣ ε i := fun i => Vp.dvd_of_le _ _ (le_of_lt (hi i))
  choose ε₁ hε₁ using hd
  refine ⟨ε₁, fun i => ?_, hε₁⟩
  have hrpos : 0 < Vp.v r := pos_iff_ne_zero.2 (fun h0 => hr (Vp.eq_zero _ h0))
  have hlt := hi i
  rw [hε₁ i, map_mul] at hlt
  exact (mul_lt_iff_lt_one_right hrpos).1 (by simpa [mul_comm] using hlt)

theorem isOpenUnitBallPoint_mul_and_ballRadius_lt {n : ℕ} {ε₁ : Fin n → O} {ψ₁ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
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

end TeichmullerFactorization
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
