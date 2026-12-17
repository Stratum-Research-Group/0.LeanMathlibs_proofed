import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.FunctionNormsUnderMoves
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.UntiltNormBounds
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.IdealNormsWithinTubes
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_le_max_under_move (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (j j' : χ.S →+* WittVector p O) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (hP' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j') (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j')
    (hdlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' < 1) (s : χ.S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ.C.equation p)) (j' s) ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j s)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j') := by
  obtain ⟨⟨τ, hL⟩, hD⟩ := hP
  obtain ⟨⟨τ', hL'⟩, hD'⟩ := hP'
  obtain ⟨J, hJ⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsUniquePowerSeriesExtension (p := p) (O := O) χ.n χ.S χ.C j).1
  obtain ⟨ε, ψ, hε, -, hcong⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsBallPointOfChartDistLtOne Vp χ.n χ.S hAC χ.C j j' τ τ' J hL hL' hJ hS hdlt
  obtain ⟨hLk, hdk⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ballPointIsLiftAndChartDistEqRadius Vp χ.n χ.S χ.C j τ J ε ψ hL hJ hε
  have hdeq := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartDistIndepOfLift Vp χ.n χ.S hAC χ.C j j j' (ψ.toRingHom.comp J) τ τ τ' τ hL hL hL' hLk
    (fun s => by simp) (fun s => by rw [← neg_sub]; exact neg_mem (hcong s)) hS hdlt
  have hrad : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius Vp ε = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' := hdk.symm.trans hdeq
  obtain ⟨-, -, hadd, -, -, -, hcongr, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hD'
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ.C.equation p)) (j' s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ.C.equation p)) (ψ (J s)) :=
    hcongr _ _ (hcong s)
  have h2 : ψ (J s) = j s + ψ (J s - algebraMap (WittVector p O) _ (j s)) := by
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]; ring
  have h3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ.C.equation p)) (ψ (J s - algebraMap (WittVector p O) _ (j s))) ≤
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' := by
    rw [← hrad]
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.normLeRadiusOfConstantCoeffZero Vp χ.n _ ε ψ _ _ hε hD'
    rw [map_sub, hJ.1 s]
    simp [MvPowerSeries.algebraMap_apply]
  have hu := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormSymmUltrametric Vp _ _ hD hD'
  have h4 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ.C.equation p)) (j s) ≤
      max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j s)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j' (χ.C.equation p))) :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormSymmUltrametric Vp _ _ hD' hD).2 (j s)
  have h5 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j' (χ.C.equation p)) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' := by
    rw [← hu.1]
    refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartEquationNormLeDist Vp χ.n χ.S hAC χ.C j j' τ τ' hL hL' hS hdlt).trans ?_
    exact mul_le_of_le_one_left (by positivity) (Vp.le_one _)
  rw [h1, h2]
  refine (hadd _ _).trans (max_le ?_ (h3.trans (le_max_right _ _)))
  exact h4.trans (max_le (le_max_left _ _) (h5.trans (le_max_right _ _)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.idealNormWithinTube_under_small_move (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (j j' : χ.S →+* WittVector p O) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (hP' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j') (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j')
    (I : V.IdealSheafData) (T : Γ(V, ⊤)) (N : ℕ) (hN : 1 ≤ N) (hUU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormBoundedByFunctionPow Vp χ j I T N)
    (hlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j T < 1) (hfn : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j' T = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j T)
    (hd : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' : ℝ) ≤ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j T ^ N : NNReal) : ℝ)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormBoundedByFunctionPow Vp χ j' I T N := by
  have hdlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' < 1 := by
    have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j T ^ N < 1 := pow_lt_one₀ (by positivity) hlt (by omega)
    have : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' : ℝ) < 1 := lt_of_le_of_lt hd (by exact_mod_cast h1)
    exact_mod_cast this
  have hpow : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j T ^ N ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j T ^ (N - 1) :=
    pow_le_pow_of_le_one (by positivity) hlt.le (by omega)
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormBoundedByFunctionPow at hUU ⊢
  rw [hfn]
  apply Real.sSup_le _ (by positivity)
  rintro r ⟨s, hs, rfl⟩
  have hm := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_le_max_under_move Vp hAC χ j j' hP hP' hS hdlt s
  have hbdd : BddAbove {r | ∃ s : χ.S, Ideal.Quotient.mk _ s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap χ.c) ∧
      r = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j s) : ℝ)} := by
    refine ⟨1, ?_⟩
    rintro r ⟨s, -, rfl⟩
    exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_le_one Vp hP.2 _
  have hjs : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j s) : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j I :=
    le_csSup hbdd ⟨s, hs, rfl⟩
  have hm' : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ.C.equation p)) (j' s) : ℝ) ≤
      max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j s) : ℝ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' : ℝ) := by exact_mod_cast hm
  refine hm'.trans (max_le (hjs.trans hUU) (hd.trans ?_))
  exact_mod_cast hpow

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.IdealNormsWithinTubes
