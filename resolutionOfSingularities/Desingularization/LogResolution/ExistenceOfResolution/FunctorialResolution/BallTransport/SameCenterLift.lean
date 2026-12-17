import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.EtalePushforward
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.RingNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.EtaleLifting
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.SameCenterLift
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.strictChartsSameCenterLift : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartsSameCenterLift.{u} p := by
  intro s X O _ _ _ Vp hAC hSF χ₁ L₁ γ₁ h₁ χ₂ L₂ γ₂ h₂ j₁ j₂ hc₁ hc₂ w hw₁ hw₂
  set ξ := j₁ (χ₁.C.equation p) with hξdef
  have hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ := hc₁.2
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp ξ hξ
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp (j₂ (χ₂.C.equation p)) hc₂.2
  have hm₁ : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ₁ j₁).base (IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {ξ})) = w := by
    obtain ⟨P', hP', hcl⟩ := hw₁
    rw [← hP', Category.comp_id]
    exact hcl _ (IsLocalRing.isClosed_singleton_closedPoint _)
  have hm₂ : w ∈ Set.range χ₂.c.base := by
    obtain ⟨P', hP', hcl⟩ := hw₂
    rw [Category.comp_id] at hP'
    refine ⟨(Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ₂ j₂))).base
      (IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {j₂ (χ₂.C.equation p)})), ?_⟩
    have h := hcl _ (IsLocalRing.isClosed_singleton_closedPoint _)
    rw [hP', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltPoint_eq] at h
    exact h
  obtain ⟨η, hη⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.etale_maps_lift_untilt_points O Vp hAC hSF ξ hξ X.V (χ₂.S ⧸ Ideal.span {χ₂.C.equation p}) χ₂.c χ₂.et
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ₁ j₁) (IsLocalRing.closedPoint _) (fun x => by
      show x ∈ IsLocalRing.maximalIdeal _ ↔ _
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isUnit_iff_quotientNorm_eq_one Vp ξ hξ,
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.untiltRingNorm_eq_quotientUntiltNorm]
      exact ⟨fun h0 => lt_of_le_of_ne (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_le_one Vp ξ x) h0, ne_of_lt⟩) (hm₁ ▸ hm₂)
  obtain ⟨j₀, hj₀, hj₀ξ, hj₀η⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.chart_untilt_point_move_etale Vp hAC hSF X.π χ₁ h₁.2.2.2.2.1 j₁ hc₁ χ₂ h₂.2.2.2.2.1 η hη
  refine ⟨j₀, hj₀, hj₀ξ.symm, ?_⟩
  have hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ₂ j₀ = (Ideal.quotEquivOfEq hj₀ξ.symm).toRingHom.comp η := by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun t => ?_)
    simp only [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom_mk, ← hj₀η t, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, Ideal.quotEquivOfEq_mk]
  show _ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ₁ j₁ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ₂ j₀
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltPoint_eq χ₂ j₀, hq, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hη]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.SameCenterLift
