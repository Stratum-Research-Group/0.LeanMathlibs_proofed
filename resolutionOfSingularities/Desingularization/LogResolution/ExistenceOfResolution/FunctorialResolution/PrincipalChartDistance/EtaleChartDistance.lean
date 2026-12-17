import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.RelocationToCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.SamePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.TransportConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.UnramifiedUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.ChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartResidueMapSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.EtaleChartDistance
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.hasSameCenter_of_common (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {S : Type u} [CommRing S] {j j₁ j₂ : S →+* WittVector p O}
    (h₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j₁) (h₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j₂) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j₁ j₂ := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.hasSameCenter_iff] at h₁ h₂ ⊢
  intro s
  exact (h₁ s).symm.trans (h₂ s)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.chartDist_le_of_ballTransport (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.PrincipalChartsBallTransport.{u} p) {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (hSF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp) (χ₁ χ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (h₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.HasMonomialBoundary χ₁ X.π)
    (h₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.HasMonomialBoundary χ₂ X.π) (j₁ j₁' : χ₁.S →+* WittVector p O) (j₂ j₂' : χ₂.S →+* WittVector p O)
    (c₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₁ j₁) (c₁' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₁ j₁') (c₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₂ j₂) (c₂' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₂ j₂')
    (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₁ χ₂ j₁ j₂) (P' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₁ χ₂ j₁' j₂') (S₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j₁ j₁')
    (S₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j₂ j₂') (hd : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ₁.C j₁ j₁' : ℝ) < 1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ₂.C j₂ j₂' ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ₁.C j₁ j₁' := by
  obtain ⟨k₂, ck₂, Pk, Sk, hk⟩ := hB s X O Vp hAC hSF χ₁ χ₂ h₁ h₂ j₁ j₁' j₂ c₁ c₁' c₂ P S₁ hd
  have Pkk : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₂ χ₂ k₂ j₂' :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.isSamePoint_trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.same_untilt_point_symm χ₁ χ₂ j₁' k₂ Pk) P'
  have hu := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.sub_mem_span_of_isSamePoint Vp χ₂ k₂ j₂' c₂'.2 Pkk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.hasSameCenter_of_common Vp Sk S₂)
  obtain ⟨τ₂, hτ₂⟩ := c₂.1
  obtain ⟨τk, hτk⟩ := ck₂.1
  obtain ⟨τ₂', hτ₂'⟩ := c₂'.1
  have hdk : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ₂.C j₂ k₂ < 1 := by
    have : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ₂.C j₂ k₂ : ℝ) < 1 := lt_of_le_of_lt (by exact_mod_cast hk) hd
    exact_mod_cast this
  have heq := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartDistIndepOfLift Vp χ₂.n χ₂.S hAC χ₂.C j₂ j₂ k₂ j₂' τ₂ τ₂ τk τ₂' hτ₂ hτ₂ hτk hτ₂'
    (fun x => by rw [sub_self]; exact Ideal.zero_mem _)
    (fun x => by rw [← neg_sub]; exact (Ideal.neg_mem_iff _).2 (hu x)) Sk hdk
  rw [heq]
  exact hk

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.chartDistEtale_of_ballTransport (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.PrincipalChartsBallTransport.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.ChartDistanceIndependentOfChart.{u} p := by
  intro s X O _ _ _ Vp hAC hSF χ₁ L₁ γ₁ h₁ _ χ₂ h₂ j₁ j₁' j₂ j₂' c₁ c₁' c₂ c₂' P P' S₁ S₂ hd
  have π₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.HasMonomialBoundary χ₁ X.π := h₁.2.2.2.2.1
  have π₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.HasMonomialBoundary χ₂ X.π := h₂.1
  have hle := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.chartDist_le_of_ballTransport hB X Vp hAC hSF χ₁ χ₂ π₁ π₂ j₁ j₁' j₂ j₂' c₁ c₁' c₂ c₂' P P' S₁ S₂ hd
  have hd₂ : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ₂.C j₂ j₂' : ℝ) < 1 := lt_of_le_of_lt (by exact_mod_cast hle) hd
  have hge := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.chartDist_le_of_ballTransport hB X Vp hAC hSF χ₂ χ₁ π₂ π₁ j₂ j₂' j₁ j₁' c₂ c₂' c₁ c₁'
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.same_untilt_point_symm χ₁ χ₂ j₁ j₂ P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.same_untilt_point_symm χ₁ χ₂ j₁' j₂' P') S₂ S₁ hd₂
  exact le_antisymm hle hge

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.ballTransport_of_centerTransport_of_distanceNonincreasing (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.PrincipalChartsCenterTransport.{u} p) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.PrincipalChartsDistanceNonincreasing.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.PrincipalChartsBallTransport.{u} p := by
  intro s X O _ _ _ Vp hAC hSF χ₁ χ₂ h₁ h₂ j₁ j₁' j₂ c₁ c₁' c₂ P S₁ hd
  obtain ⟨j₂', c₂', P', S₂⟩ := hL s X O Vp hAC hSF χ₁ χ₂ h₁ h₂ j₁ j₁' j₂ c₁ c₁' c₂ P S₁
  exact ⟨j₂', c₂', P', S₂, hD s X O Vp hAC hSF χ₁ χ₂ h₁ h₂ j₁ j₁' j₂ j₂' c₁ c₁' c₂ c₂' P P' S₁ S₂ hd⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.EtaleChartDistance
