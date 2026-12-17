import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.RadiusOfCloseBalls
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.RadiusPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.RelocationToCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.SupremaOnBalls
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.BallNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.ChartIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.SameUntiltPointBounds
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.supOnBall_nonneg (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (γ : Fin χ.n → ℕ)
    (j : χ.S →+* WittVector p O) (I : V.IdealSheafData) : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.supOnBall Vp χ γ j I := by
  refine Real.sSup_nonneg fun r hr => ?_
  obtain ⟨j', -, -, -, rfl⟩ := hr
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.untiltIdealNorm_nonneg Vp χ j' I

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.ballRadius_eq_of_sameUntiltPoint (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s)
    {χ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p} {L₁ : Fin s → Finset (Fin χ₁.n)} {γ₁ : Fin χ₁.n → ℕ} (h₁ : χ₁.IsStrictWithColours X L₁ γ₁)
    {χ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p} {L₂ : Fin s → Finset (Fin χ₂.n)} {γ₂ : Fin χ₂.n → ℕ} (h₂ : χ₂.IsStrictWithColours X L₂ γ₂)
    {j₁ : χ₁.S →+* WittVector p O} {j₂ : χ₂.S →+* WittVector p O} (hj₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₁ j₁) (hj₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₂ j₂)
    (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₁ χ₂ j₁ j₂) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j₁ (χ₁.C.equation p)) (j₁ (∏ l, χ₁.C.coord l ^ γ₁ l)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j₂ (χ₂.C.equation p)) (j₂ (∏ l, χ₂.C.coord l ^ γ₂ l)) := by
  have e1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.radius_pow_eq_untiltIdealNorm Vp h₁ hj₁.2
  have e2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.radius_pow_eq_untiltIdealNorm Vp h₂ hj₂.2
  have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ideal_norm_chart_independent p X.V X.π O Vp χ₁ χ₂ j₁ j₂ hj₁ hj₂ hS
  rw [← e1, ← e2] at e
  have hr : X.r0 ≠ 0 := by have := X.r0_ge; omega
  exact (pow_left_inj₀ (by positivity) (by positivity) hr).1 (NNReal.coe_injective e)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.supOnBall_le_of_sameUntiltPoint (hBT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartsBallTransport.{u} p) (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (hSF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp)
    {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (I : X.V.IdealSheafData)
    {χ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p} {L₁ : Fin s → Finset (Fin χ₁.n)} {γ₁ : Fin χ₁.n → ℕ} (h₁ : χ₁.IsStrictWithColours X L₁ γ₁)
    {χ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p} {L₂ : Fin s → Finset (Fin χ₂.n)} {γ₂ : Fin χ₂.n → ℕ} (h₂ : χ₂.IsStrictWithColours X L₂ γ₂)
    {j₁ : χ₁.S →+* WittVector p O} {j₂ : χ₂.S →+* WittVector p O} (hj₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₁ j₁) (hj₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₂ j₂)
    (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₁ χ₂ j₁ j₂) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.supOnBall Vp χ₁ γ₁ j₁ I ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.supOnBall Vp χ₂ γ₂ j₂ I := by
  have hR := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.ballRadius_eq_of_sameUntiltPoint Vp X h₁ h₂ hj₁ hj₂ hS
  obtain ⟨⟨τ, hl⟩, hdist⟩ := hj₁
  have hR1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.radius_eq_prod_and_lt_one Vp h₁ hl hdist
  refine Real.sSup_le (fun r hr => ?_) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.supOnBall_nonneg Vp χ₂ γ₂ j₂ I)
  obtain ⟨j₁', hj₁', hsc, hd, rfl⟩ := hr
  have hd1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ₁.C j₁ j₁' : ℝ) < 1 := by
    refine lt_of_le_of_lt hd ?_
    rw [hR1.1]; exact_mod_cast hR1.2
  obtain ⟨j₂', hj₂', hS', hsc', hd'⟩ :=
    hBT s X O Vp hAC hSF χ₁ L₁ γ₁ h₁ χ₂ L₂ γ₂ h₂ j₁ j₁' j₂ ⟨⟨τ, hl⟩, hdist⟩ hj₁' hj₂ hS hsc hd1
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ideal_norm_chart_independent p X.V I O Vp χ₁ χ₂ j₁' j₂' hj₁' hj₂' hS']
  refine le_csSup ⟨1, fun x hx => ?_⟩ ⟨j₂', hj₂', hsc', ?_, rfl⟩
  · obtain ⟨_, -, -, -, rfl⟩ := hx
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.untiltIdealNorm_le_one Vp χ₂ _ I
  · rw [← hR]
    exact le_trans (by exact_mod_cast hd') hd

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.supOnBall_eq_of_sameUntiltPoint (hBT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartsBallTransport.{u} p) (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (hSF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp)
    {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (I : X.V.IdealSheafData)
    {χ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p} {L₁ : Fin s → Finset (Fin χ₁.n)} {γ₁ : Fin χ₁.n → ℕ} (h₁ : χ₁.IsStrictWithColours X L₁ γ₁)
    {χ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p} {L₂ : Fin s → Finset (Fin χ₂.n)} {γ₂ : Fin χ₂.n → ℕ} (h₂ : χ₂.IsStrictWithColours X L₂ γ₂)
    {j₁ : χ₁.S →+* WittVector p O} {j₂ : χ₂.S →+* WittVector p O} (hj₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₁ j₁) (hj₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₂ j₂)
    (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₁ χ₂ j₁ j₂) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.supOnBall Vp χ₁ γ₁ j₁ I = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.supOnBall Vp χ₂ γ₂ j₂ I :=
  le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.supOnBall_le_of_sameUntiltPoint hBT Vp hAC hSF X I h₁ h₂ hj₁ hj₂ hS)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.supOnBall_le_of_sameUntiltPoint hBT Vp hAC hSF X I h₂ h₁ hj₂ hj₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.same_untilt_point_symm χ₁ χ₂ j₁ j₂ hS))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.SameUntiltPointBounds
