import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.RelocationToCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.MoveEquivariance
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.BallStability
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.ChartDistance
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.IdentityOverBase
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.SameUntiltPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.NormSets
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.StartFromEtaleDistance
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.untiltNorm_coord_eq_of_dist_lt_one (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j j' : χ.S →+* WittVector p O)
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (hj' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j') (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' < 1) (l : Fin χ.n) (hl : l ∈ χ.C.xs) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (χ.C.coord l)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ.C.equation p)) (j' (χ.C.coord l)) := by
  obtain ⟨⟨τ, hτ, h0, -⟩, hξ⟩ := hj
  obtain ⟨-, hξ'⟩ := hj'
  obtain ⟨w, hw, hjw⟩ := hτ l hl
  obtain ⟨hT, hmul, -, -, -, -, -, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hξ
  obtain ⟨hT', hmul', hadd', -, -, -, -, -, -, hunit', -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hξ'
  have e1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (χ.C.coord l)) = Vp.v (τ l) := by rw [hjw, hmul, hT, hunit w hw, mul_one]
  have e2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ.C.equation p)) (j (χ.C.coord l)) = Vp.v (τ l) := by rw [hjw, hmul', hT', hunit' w hw, mul_one]
  have hτ0 : Vp.v (τ l) ≠ 0 := by
    intro h
    apply h0
    refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
    rw [Vp.eq_zero _ h, zero_pow]
    have := χ.C.α_pos l hl
    omega
  have hterm := Finset.le_sup (f := fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ.C.equation p)) (j' (χ.C.coord i) - j (χ.C.coord i)) /
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ.C.equation p)) (j (χ.C.logCoordOrOne i))) (Finset.mem_univ l)
  have hν : χ.C.logCoordOrOne l = χ.C.coord l := if_pos hl
  simp only [hν, e2] at hterm
  have hlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ.C.equation p)) (j' (χ.C.coord l) - j (χ.C.coord l)) < Vp.v (τ l) := by
    have := lt_of_le_of_lt hterm hd
    rwa [div_lt_one (pos_iff_ne_zero.mpr hτ0)] at this
  obtain ⟨b, hb⟩ : ∃ b, j' (χ.C.coord l) = j (χ.C.coord l) + b := ⟨_, (add_sub_cancel _ _).symm⟩
  rw [hb, add_sub_cancel_left] at hlt
  rw [e1, hb]
  apply le_antisymm
  · have h1 := hadd' (j (χ.C.coord l) + b) (-b)
    rw [add_neg_cancel_right, e2] at h1
    have hnb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ.C.equation p)) (-b) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ.C.equation p)) b := by
      rw [neg_eq_neg_one_mul, hmul', hunit' _ isUnit_one.neg, one_mul]
    rw [hnb] at h1
    rcases le_max_iff.mp h1 with h | h
    · exact h
    · exact absurd h (not_le.mpr hlt)
  · calc _ ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ.C.equation p)) (j (χ.C.coord l))) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ.C.equation p)) b) := hadd' _ _
      _ = Vp.v (τ l) := by rw [e2]; exact max_eq_left hlt.le

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.untiltIdealNorm_le_one (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (J : V.IdealSheafData) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J ≤ 1 := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm
  exact Real.sSup_le (by rintro r ⟨s, -, rfl⟩; exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_le_one _ _ _) zero_le_one

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.untiltIdealNorm_nonneg (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (J : V.IdealSheafData) : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm
  exact Real.sSup_nonneg (by rintro r ⟨s, -, rfl⟩; positivity)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.equivariant_over_base_id (hDV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.ChartDistanceIndependentOfChart.{u} p) {sB : ℕ} (Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveEquivariant Bs Bs.X (𝟙 Bs.X.V) (𝟙 Bs.X.V) := by
  intro O _ _ _ Vp hAC hSF χ L γ hχ χ' L' γ' hχ' j j' hj hj' hM
  obtain ⟨w, hw1, hw2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.exists_common_center_of_move Vp hAC Bs hj hj' hM
  refine ⟨w, hw1, hw2, ?_⟩
  intro χW hW jW jW' hjW hjW' hIW hIW' hSCW l hl
  obtain ⟨χB, LB, γB, jB, jB', hχB, hoi, hjB, hjB', hI, hI', hSC, hd⟩ := hM
  rw [Scheme.IdealSheafData.comap_id] at hW
  have hS1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χB χW jB jW := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.same_untilt_point_symm _ _ _ _
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.sameUntiltPoint_trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.sameUntiltPoint_of_imagePoint_id hIW) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.sameUntiltPoint_of_imagePoint_id hI))
  have hS2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χB χW jB' jW' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.same_untilt_point_symm _ _ _ _
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.sameUntiltPoint_trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.sameUntiltPoint_of_imagePoint_id hIW') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.sameUntiltPoint_of_imagePoint_id hI'))
  have hd1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χB.C jB jB' : ℝ) < 1 :=
    hd.trans_le (pow_le_one₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.untiltIdealNorm_nonneg Vp χ j _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.untiltIdealNorm_le_one Vp χ j _))
  have heq := hDV sB Bs.X O Vp hAC hSF χB LB γB hχB hoi χW hW jB jB' jW jW' hjB hjB' hjW hjW' hS1 hS2 hSC hSCW hd1
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.untiltNorm_coord_eq_of_dist_lt_one Vp χW jW jW' hjW hjW' ?_ l hl
  rw [heq]
  exact_mod_cast hd1

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.tower_start_over_base_of_distance_etale (p : ℕ) [Fact p.Prime] (hDV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.ChartDistanceIndependentOfChart.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.BaseOverItself.{u} p :=
  fun _ Bs => ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.isOverBase_id Bs, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.equivariant_over_base_id hDV Bs,
    fun J hJ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.stableOverBase_of_isBallStable Bs J hJ⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.StartFromEtaleDistance
