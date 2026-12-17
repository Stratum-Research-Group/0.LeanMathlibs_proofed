import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.RootExponentCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.SmallRootExponent
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.BallPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.TiltsOfStrictCharts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallStability
open AlgebraicGeometry

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.window_ideal_ball_stable_of_root_tilt_ideal (p : ℕ) [Fact p.Prime] (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerNormsConstantOnBalls.{u} p) (hTI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TiltIdealOnEveryStrictChart.{u} p)
    (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.RootExponentAtLeastTwo.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowIdealBallStable.{u} p := by
  intro s T hT Θ X J K hJ hA hK
  refine ⟨hK.1, hK.2.1, ?_⟩
  intro O _ _ _ Vp hac hsf χ L γ hstr j j' hj hj' hsc hd
  have hr : 2 ≤ X.r0 := hR s X χ L γ hstr O Vp j hj
  have hα : ∀ i, χ.C.α i = X.r0 * γ i := hstr.2.2.2.1
  have hγ : ∀ l ∈ χ.C.xs, 1 ≤ γ l := hstr.2.2.2.2.2.2.1
  have hL : ∀ m, L m ⊆ χ.C.xs := fun m => (hstr.2.2.2.2.2.2.2 m).1
  obtain ⟨tb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.nonempty_tilt_of_strict_chart X χ L γ hstr
  obtain ⟨Jb, hJb, hJin⟩ := hTI s X J Θ.D hJ (fun z hz => by
      obtain ⟨χ₀, L₀, γ₀, h1, h2, h3, tb₀, Jb₀, h4, -⟩ := hA.2.2 z hz
      exact ⟨χ₀, L₀, γ₀, h1, h2, h3, tb₀, Jb₀, h4⟩) χ L γ hstr tb
  obtain ⟨τb, hc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.exists_corresponding_tilt_point Vp hac χ j hj
  obtain ⟨τb', hc'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.exists_corresponding_tilt_point Vp hac χ j' hj'
  rw [hK.2.2 O Vp hac hsf χ L γ hstr tb Jb hJb j τb hj hc,
    hK.2.2 O Vp hac hsf χ L γ hstr tb Jb hJb j' τb' hj' hc']
  obtain ⟨hsb, hdb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.ball_descent Vp hac χ X.r0 hr γ hα j j' hj hj' _ _ hc hc' hsc hd
  rw [map_prod (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb)] at hdb
  simp only [map_pow] at hdb
  have hball : ∀ (O₁ : Type u) [CommRing O₁] [CharP O₁ p] [PerfectRing O₁ p] (V₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O₁),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V₁ →
      ∀ σb σb' : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* O₁,
        _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V₁ χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb) → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V₁ χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb') → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasSameCenter V₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb') →
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V₁ χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb') : ℝ) < V₁.v (∏ l, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb) (χ.C.coord l) ^ γ l) →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt V₁ (tb.point σb) Jb = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt V₁ (tb.point σb') Jb := by
    intro O₁ _ _ _ V₁ hac₁ hsf₁ σb σb' ht ht' hsb₁ hd₁
    obtain ⟨k, hk, hkc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.exists_chartUntiltPoint_of_isTiltPoint V₁ χ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb) ht
    obtain ⟨k', hk', hkc'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.exists_chartUntiltPoint_of_isTiltPoint V₁ χ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb') ht'
    have hd₂ : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V₁ χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb') : ℝ) < V₁.v ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom σb) (∏ l, χ.C.coord l ^ γ l)) := by
      simpa only [map_prod, map_pow] using hd₁
    obtain ⟨hsc₁, hdv₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.ball_ascent V₁ hac₁ χ X.r0 hr γ hα k k' hk hk' _ _ hkc hkc' hsb₁ hd₂
    rw [hJb.2.2 O₁ V₁ hac₁ hsf₁ k σb hk hkc, hJb.2.2 O₁ V₁ hac₁ hsf₁ k' σb' hk' hkc',
      hJ.2.2 O₁ V₁ hac₁ hsf₁ χ L γ hstr k k' hk hk' hsc₁ hdv₁]
  have key := hB s T hT χ.n χ.S χ.C hstr.1 γ hγ tb L hL Jb hJin hJb.1 hJb.2.1 hball O Vp hac hsf τb τb'
    hc.1 hc'.1 hsb hdb
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltWindowNorm
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [key (i : ℕ)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.window_ideal_ball_stable (p : ℕ) [Fact p.Prime] (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerNormsConstantOnBalls.{u} p) (hTI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TiltIdealOnEveryStrictChart.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowIdealBallStable.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.window_ideal_ball_stable_of_root_tilt_ideal p hB hTI _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.two_le_rootExponent

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallStability
