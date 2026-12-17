import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.UntiltIdealNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.NormSets
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.IntegralClosurePowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.InvarianceConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.TowerNorms
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.untiltNorm_zero (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ 0 = 0 := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm
  refine le_antisymm (csInf_le (OrderBot.bddBelow _) ⟨0, ?_, map_zero _⟩) bot_le
  show (0 : WittVector p O) ∈ Ideal.span _
  exact Submodule.zero_mem _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.untiltDistance_self (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp C j j = 0 := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.untiltNorm_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.sameCentre_refl (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {S : Type u} [CommRing S] (j : S →+* WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j := fun s => by simp

end

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.towerLastIdealNormEq_of_ballLe (p : ℕ) [Fact p.Prime] (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.TowerStepNormLeOnBall.{u} p) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.ExistsStrictChartImagePoint.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.TowerLastIdealNormEq.{u} p := by
  intro Tr hTr s0 X0 I M hM L' Θ D T J K hT hL O _ _ _ Vp hAC hF χ j hχ hj
  obtain ⟨-, hSB, -, -, -, -, hπ, -⟩ := hT L' (Nat.lt_succ_self _)
  obtain ⟨χ', Lc, γ, j', hχ', hj', hImg⟩ :=
    hE _ _ (T.level L').2 (T.level (L' + 1)).2 (T.ν L') hπ O Vp hAC hF χ j hχ hj
  have e1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j (I.comap (T.toBase (L' + 1))) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ' j' (I.comap (T.toBase L')) := by
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j (I.comap (T.ν L' ≫ T.toBase L')) = _
    rw [Scheme.IdealSheafData.comap_comp]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_comap Vp (T.ν L') _ χ j χ' j' hImg
  have e2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j ((J L').comap (T.ν L')) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ' j' (J L') :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_comap Vp (T.ν L') _ χ j χ' j' hImg
  rw [e1, e2, hSB.2.2 O Vp hAC hF χ' Lc γ hχ' j' hj']
  congr 1
  have hbdd : BddAbove {r : ℝ | ∃ j'' : χ'.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ' j'' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j' j'' ∧
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ'.C j' j'' : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ'.C.equation p)) (j' (∏ l, χ'.C.coord l ^ γ l)) ∧
      r = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ' j'' (I.comap (T.toBase L'))} :=
    ⟨1, by
      rintro r ⟨j'', -, -, -, rfl⟩
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm
      exact Real.sSup_le (by rintro r ⟨s, -, rfl⟩; exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_le_one _ _ _) zero_le_one⟩
  have hmem : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ' j' (I.comap (T.toBase L')) ∈ {r : ℝ | ∃ j'' : χ'.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ' j'' ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j' j'' ∧ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ'.C j' j'' : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ'.C.equation p)) (j' (∏ l, χ'.C.coord l ^ γ l)) ∧
      r = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ' j'' (I.comap (T.toBase L'))} :=
    ⟨j', hj', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.sameCentre_refl Vp j', by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.untiltDistance_self, NNReal.coe_zero]; exact NNReal.coe_nonneg _, rfl⟩
  refine le_antisymm (le_csSup hbdd hmem) (csSup_le ⟨_, hmem⟩ ?_)
  rintro r ⟨j'', hj'', hc, hd, rfl⟩
  exact hB Tr hTr s0 X0 I M hM L' Θ D T J K hT hL O Vp hAC hF χ j hχ hj χ' Lc γ j' hχ' hj' hImg j'' hj'' hc hd

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.windowTowerComapIsEffectiveCartier_of_imageCharts (p : ℕ) [Fact p.Prime] (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.TowerStepNormLeOnBall.{u} p) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.ExistsStrictChartImagePoint.{u} p) (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IntegrallyClosedIdealEqOfUntiltNormEq.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowerComapIsEffectiveCartier.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.windowTowerComapIsEffectiveCartier_of_towerNorm_of_valuative p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.towerLastIdealNormEq_of_ballLe p hB hE) hV

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.TowerNorms
