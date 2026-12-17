import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.EffectiveCartierComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallIdeals.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.TeichmullerSpanMembership
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallIdeals.TeichmullerFactor
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallIdeals.exists_mul_teichmuller_of_forall_ball_points (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O))
    (hv : Vp.v π₀ < 1) (a : O) (ha : a ≠ 0) (F : MvPowerSeries (Fin n) (WittVector p O))
    (hF : ∀ (ε : Fin n → O) (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint Vp ε ψ → ∃ q : WittVector p O, ψ F - q * WittVector.teichmuller p a ∈ Ideal.span {ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)}) :
    ∃ Q : MvPowerSeries (Fin n) (WittVector p O),
      F - Q * algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p a) ∈
        Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h} := by
  have hW := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.windowLemmaUnitBall Vp n π₀ h F a hv ha (fun ε ψ hψ => by
    have hN := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DistinguishedPowerSeries.isDistinguished_apply_distinguishedPowerSeries Vp π₀ h hv ψ)
    obtain ⟨q, hq⟩ := hF ε ψ hψ
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hq
    refine (hN.2.2.2.1 _ _).2 (Ideal.mem_span_pair.2 ⟨q, r, ?_⟩)
    rw [hr]
    ring)
  obtain ⟨Q, K, e⟩ := Ideal.mem_span_pair.1 hW
  refine ⟨Q, Ideal.mem_span_singleton'.2 ⟨K, ?_⟩⟩
  rw [← e]
  ring

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallIdeals.TeichmullerFactor
