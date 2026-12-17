import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.MonomialNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.UntiltIdealNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.PullbackOverCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.ChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.UntiltNormsOnBalls
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.InvarianceConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.StrictImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.SupportBounds
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.TowerInduction
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.tower_ball_bound_at_stage (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.SchwarzLemmaOnCharts.{u} p) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.CartierNormConstantOnBalls.{u} p) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.ExistsStrictChartImagePoint.{u} p)
    (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (hTr : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr) {s0 : ℕ} {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0)
    (I : X0.V.IdealSheafData) (L : ℕ) (Θ : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (D : ℕ → ℕ) (J K : ∀ j, (T.level j).2.V.IdealSheafData)
    (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T I L Θ D J K)
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp)
    (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp) :
    ∀ k, k ≤ L → ∀ (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart (T.level k).2.V p) (Lc : Fin (T.level k).1 → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ)
      (j : χ.S →+* WittVector p O), χ.IsStrictWithColours (T.level k).2 Lc γ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j →
      ∀ r ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.ballNormValues Vp χ γ j (I.comap (T.toBase k)),
        r ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j (I.comap (T.toBase k)))
          ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ l, χ.C.coord l ^ γ l)) : ℝ) ^ (k + 1))
  | 0, _, χ, Lc, γ, j, hχ, hj => by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.schwarz_bound_on_ball hS (I.comap (T.toBase 0)) Vp hAC hF χ γ j hj (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.untiltNorm_radius_lt_one Vp hχ j hj) 1 zero_le_one
      (fun j'' _ _ _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.untiltIdealNorm_le_one Vp χ j'' _)
    simpa [one_mul, pow_one] using this
  | k + 1, hk, χ, Lc, γ, j, hχ, hj => by
    obtain ⟨hD, -, -, -, -, -, hπ, hTm, -⟩ := hT k (by omega)
    have hCart := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.comap_isEffectiveCartier_and_support_subset Tr T I L Θ D J K hTr hT k (by omega)
    have hrad0 : (0 : ℝ) ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ l, χ.C.coord l ^ γ l)) : ℝ) := NNReal.coe_nonneg _
    have hrad1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.untiltNorm_radius_lt_one Vp hχ j hj
    have eI : ∀ (χ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart (T.level (k + 1)).2.V p) (j₁ : χ₁.S →+* WittVector p O) (χ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart (T.level k).2.V p)
        (j₂ : χ₂.S →+* WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver (T.ν k) χ₁ j₁ χ₂ j₂ →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ₁ j₁ (I.comap (T.toBase (k + 1))) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ₂ j₂ (I.comap (T.toBase k)) := by
      intro χ₁ j₁ χ₂ j₂ h
      show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ₁ j₁ (I.comap (T.ν k ≫ T.toBase k)) = _
      rw [Scheme.IdealSheafData.comap_comp]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_comap Vp (T.ν k) _ χ₁ j₁ χ₂ j₂ h
    obtain ⟨χk, Lk, γk, jk, hχk, hjk, hImgk⟩ :=
      hE _ _ (T.level k).2 (T.level (k + 1)).2 (T.ν k) hπ O Vp hAC hF χ j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.isStrict_of_isStrictWithColours hχ) hj
    have hradk : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (jk (χk.C.equation p)) (jk (∏ l, χk.C.coord l ^ γk l)) : ℝ) =
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ l, χ.C.coord l ^ γ l)) : ℝ) := by
      calc _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χk jk (T.level k).2.Tm := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.untiltIdealNorm_monomial_ideal Vp hχk jk).symm
        _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j ((T.level k).2.Tm.comap (T.ν k)) :=
          (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_comap Vp (T.ν k) _ χ j χk jk hImgk).symm
        _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j (T.level (k + 1)).2.Tm := by rw [hTm]
        _ = _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.untiltIdealNorm_monomial_ideal Vp hχ j
    have hsk_le : sSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.ballNormValues Vp χk γk jk (I.comap (T.toBase k))) ≤
        max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j (I.comap (T.toBase (k + 1))))
          ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ l, χ.C.coord l ^ γ l)) : ℝ) ^ (k + 1)) := by
      refine csSup_le ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.untiltIdealNorm_mem_ballNormValues Vp χk γk jk hjk _⟩ fun r hr => ?_
      have := tower_ball_bound_at_stage hS hC hE Tr hTr T I L Θ D J K hT O Vp hAC hF k (by omega) χk Lk γk jk hχk hjk r hr
      rwa [hradk, ← eI χ j χk jk hImgk] at this
    have hs : ∀ j'' : χ.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j'' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j'' → (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j'' : ℝ) < 1 →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j'' (I.comap (T.toBase (k + 1))) ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j (I.comap (T.toBase (k + 1))))
          ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ l, χ.C.coord l ^ γ l)) : ℝ) ^ (k + 1)) := by
      intro j'' hj'' hc hd
      obtain ⟨χq, Lq, γq, jq, hχq, hjq, hImgq⟩ :=
        hE _ _ (T.level k).2 (T.level (k + 1)).2 (T.ν k) hπ O Vp hAC hF χ j'' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.isStrict_of_isStrictWithColours hχ) hj''
      refine le_trans ?_ hsk_le
      rw [eI χ j'' χq jq hImgq]
      refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.untiltIdealNorm_le_sSup_ballNormValues Vp χq γq jq hjq _).trans ?_
      have hSBq := (hT k (by omega)).2.1.2.2 O Vp hAC hF χq Lq γq hχq jq hjq
      have hSBk := (hT k (by omega)).2.1.2.2 O Vp hAC hF χk Lk γk hχk jk hjk
      have hcc := hC _ (T.level (k + 1)).2 _ hCart.1 hCart.2 O Vp hAC hF χ Lc γ hχ j j'' hj hj'' hc hd
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_comap Vp (T.ν k) _ χ j'' χq jq hImgq,
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_comap Vp (T.ν k) _ χ j χk jk hImgk, hSBq, hSBk] at hcc
      exact (pow_le_pow_iff_left₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.sSup_ballNormValues_nonneg Vp χq γq jq _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.sSup_ballNormValues_nonneg Vp χk γk jk _) hD.ne').mp hcc.le
    intro r hr
    have hs0 : 0 ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j (I.comap (T.toBase (k + 1))))
        ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ l, χ.C.coord l ^ γ l)) : ℝ) ^ (k + 1)) :=
      le_max_of_le_right (pow_nonneg hrad0 _)
    refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.schwarz_bound_on_ball hS _ Vp hAC hF χ γ j hj hrad1 _ hs0 hs r hr).trans (max_le (le_max_left _ _) ?_)
    rw [max_mul_of_nonneg _ _ hrad0]
    refine max_le ?_ ?_
    · exact le_max_of_le_left (mul_le_of_le_one_right (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.untiltIdealNorm_nonneg Vp χ j _) hrad1.le)
    · exact le_max_of_le_right (le_of_eq (pow_succ _ (k + 1)).symm)

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.tower_ball_bound_of_image_strict (p : ℕ) [Fact p.Prime] (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.SchwarzLemmaOnCharts.{u} p) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.CartierNormConstantOnBalls.{u} p)
    (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.ExistsStrictChartImagePoint.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.TowerStepNormLeOnBall.{u} p := by
  intro Tr hTr s0 X0 I M hM L' Θ D T J K hT hL O _ _ _ Vp hAC hF χ j hχ hj χ' Lc γ j' hχ' hj' hImg j'' hj'' hc hd
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.tower_ball_bound_at_stage hS hC hE Tr hTr T I (L' + 1) Θ D J K hT O Vp hAC hF L' (Nat.le_succ _) χ' Lc γ j' hχ' hj' _
    ⟨j'', hj'', hc, hd, rfl⟩
  refine h1.trans (max_le le_rfl ?_)
  have hr0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.rootOrder_stage_eq Tr T I (L' + 1) Θ D J K hT L' (Nat.le_succ _)
  have hrad0 : (0 : ℝ) ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ'.C.equation p)) (j' (∏ l, χ'.C.coord l ^ γ l)) : ℝ) := NNReal.coe_nonneg _
  have hrad1 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.untiltNorm_radius_lt_one Vp hχ' j' hj').le
  have hpiM : (T.level L').2.π ^ M ≤ I.comap (T.toBase L') := by
    have h0 : X0.π ^ M ≤ I := Scheme.IdealSheafData.le_def.mpr fun U => by
      rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]; exact hM U
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.boundary_eq_comap_of_isBlowupTower Tr T I (L' + 1) Θ D J K hT L' (Nat.le_succ _), ← _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow]
    exact Scheme.IdealSheafData.comap_mono _ h0
  have hmem := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.pow_mem_chartIdeal_of_pow_le M hpiM χ' (g := ∏ i, χ'.C.coord i ^ χ'.C.α i)
    (by rw [hχ'.2.2.2.2.1]; exact Ideal.subset_span rfl)
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltNorm_le_untiltIdealNorm Vp χ' j' _ hmem
  rw [map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltNorm_pow Vp hj'.2, NNReal.coe_pow, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.untiltNorm_radius_pow_rootOrder Vp hχ' j' hj', ← pow_mul, hr0] at h2
  exact (pow_le_pow_of_le_one hrad0 hrad1 (by omega : X0.r0 * M ≤ L' + 1)).trans h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.tower_ball_bound (p : ℕ) [Fact p.Prime] (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.SchwarzLemmaOnCharts.{u} p) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.CartierNormConstantOnBalls.{u} p)
    (hSC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.StrictEtaleLogChartsExist.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.TowerStepNormLeOnBall.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.tower_ball_bound_of_image_strict p hS hC (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.existsStrictChartImagePoint_of_strictCharts p hSC)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.TowerInduction
