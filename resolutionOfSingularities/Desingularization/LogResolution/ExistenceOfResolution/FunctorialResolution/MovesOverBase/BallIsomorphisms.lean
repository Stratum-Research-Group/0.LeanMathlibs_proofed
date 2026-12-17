import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.RadiusOfCloseBalls
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.RadiusPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.SameCenterLift
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.RelocationToCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.UntiltIdealNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.OverBaseConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.SamePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.IsomorphismConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.NormSets
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltNormOnChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistUltrametricSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.BallIsomorphisms
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.untiltIdealNorm_eq_and_base_move_of_chart_move (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) {sB s : ℕ} {Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s}
    {ρ : X.V ⟶ Bs.X.V} (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase Bs X ρ) {χ χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p} {j : χ.S →+* WittVector p O}
    {j' : χ'.S →+* WittVector p O} (hm : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsSmallBaseMove Vp Bs X ρ χ j χ' j') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ' j' X.π = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j X.π ∧
    ∃ (χB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Bs.X.V p) (LB : Fin sB → Finset (Fin χB.n)) (γB : Fin χB.n → ℕ) (jB jB' : χB.S →+* WittVector p O),
      χB.IsStrictWithColours Bs.X LB γB ∧ IsOpenImmersion χB.c ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χB jB ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χB jB' ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ρ χ j χB jB ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ρ χ' j' χB jB' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp jB jB' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χB.C jB jB' < 1 ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χB.C jB' jB = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χB.C jB jB' ∧ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χB.C jB jB' : ℝ) < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j X.π ^ Bs.N := by
  obtain ⟨χB, LB, γB, jB, jB', hst, hop, hcB, hcB', hI, hI', hsc, hd⟩ := hm
  have hπ : X.π = Bs.X.π.comap ρ := hO.2.1
  have e1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j X.π = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χB jB Bs.X.π := by
    rw [hπ]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_comap Vp ρ Bs.X.π χ j χB jB hI
  have e2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ' j' X.π = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χB jB' Bs.X.π := by
    rw [hπ]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_comap Vp ρ Bs.X.π χ' j' χB jB' hI'
  obtain ⟨⟨τ, hl⟩, hdist⟩ := hcB
  obtain ⟨⟨τ', hl'⟩, hdist'⟩ := hcB'
  have hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j X.π ≤ 1 := by
    rw [e1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.untiltIdealNorm_boundary_eq Vp hst jB]; exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_le_one Vp _ _
  have hd1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χB.C jB jB' < 1 := by
    have h0 : (0 : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j X.π := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_nonneg Vp χ j X.π
    have : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χB.C jB jB' : ℝ) < 1 := hd.trans_le (pow_le_one₀ h0 hle)
    exact_mod_cast this
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp
  refine ⟨?_, χB, LB, γB, jB, jB', hst, hop, ⟨⟨τ, hl⟩, hdist⟩, ⟨⟨τ', hl'⟩, hdist'⟩, hI, hI', hsc, hd1,
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartDistUltrametric Vp χB.n χB.S hAC χB.C jB jB' jB' τ τ' τ' hl hl' hl' hsc hsc hd1 hd1).1, hd⟩
  rw [e1, e2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.untiltIdealNorm_boundary_eq Vp hst jB, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.untiltIdealNorm_boundary_eq Vp hst jB',
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupNormOnBall.untiltNorm_prod_coord_pow_exponent Vp hN hdist hl, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupNormOnBall.untiltNorm_prod_coord_pow_exponent Vp hN hdist' hl', map_prod, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow]
  by_cases hi : i ∈ χB.C.xs
  · have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.coordRadius_eq_of_chartDist_lt_one Vp hN hdist' hl hl' hd1 i
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.coordRadius, if_pos hi] at h
    rw [h]
  · rw [χB.C.α_zero i hi, pow_zero, pow_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.chart_move_symmetric (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.MoveSymmetric.{u} p := by
  intro sB Bs s X ρ hO _hC _hE O _ _ _ Vp hAC _hF χ L γ _hχ χ' L' γ' _hχ' j j' _hj _hj' hm
  obtain ⟨hpi, χB, LB, γB, jB, jB', hst, hop, hcB, hcB', hI, hI', hsc, _hd1, hsym, hd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.untiltIdealNorm_eq_and_base_move_of_chart_move Vp hAC hO hm
  exact ⟨χB, LB, γB, jB', jB, hst, hop, hcB', hcB, hI', hI, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.hasSameCenter_symm Vp hsc,
    by rw [hsym, hpi]; exact hd⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.radius_preserved_by_move (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.MovePreservesRadius.{u} p := by
  intro sB Bs s X ρ hO _hC _hE O _ _ _ Vp hAC _hF χ L γ hχ χ' L' γ' hχ' j j' hj hj' hm
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.radius_pow_eq_untiltIdealNorm Vp hχ hj.2
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.radius_pow_eq_untiltIdealNorm Vp hχ' hj'.2
  have hpi := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.untiltIdealNorm_eq_and_base_move_of_chart_move Vp hAC hO hm).1
  have hr0 : X.r0 ≠ 0 := by have := X.r0_ge; omega
  have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ'.C.equation p)) (j' (∏ l, χ'.C.coord l ^ γ' l)) ^ X.r0 =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ l, χ.C.coord l ^ γ l)) ^ X.r0 :=
    NNReal.coe_injective (h2.trans (hpi.trans h1.symm))
  exact (pow_left_inj₀ (zero_le (α := ℝ≥0)) (zero_le (α := ℝ≥0)) hr0).1 e

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.sup_iso_of_ball_symmetry_and_radius (p : ℕ) [Fact p.Prime] (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.MovesTransferToBalls.{u} p) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.MoveSymmetric.{u} p)
    (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.MovePreservesRadius.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.MoveStableOfSupNorm.{u} p := by
  intro sB Bs s X ρ hO hMC hE I J D _hD hI _hIs hJ hJs hform
  refine ⟨⟨hJ, hJs, ?_⟩, ?_⟩
  · intro O _ _ _ Vp hAC hF χ L γ hχ j j' hj hj' hc hd
    rw [hform O Vp hAC hF χ L γ hχ j hj, hform O Vp hAC hF χ L γ hχ j' hj']
    obtain ⟨hR', hball⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.radius_eq_of_close Vp hAC hχ hj hj' hc (by exact_mod_cast hd)
    rw [hR']
    congr 2
    ext r
    constructor
    · rintro ⟨j₁, h1, h2, h3, rfl⟩
      obtain ⟨h4, h5⟩ := (hball j₁ h1).2 ⟨h2, by exact_mod_cast h3⟩
      exact ⟨j₁, h1, h4, by exact_mod_cast h5, rfl⟩
    · rintro ⟨j₁, h1, h2, h3, rfl⟩
      obtain ⟨h4, h5⟩ := (hball j₁ h1).1 ⟨h2, by exact_mod_cast h3⟩
      exact ⟨j₁, h1, h4, by exact_mod_cast h5, rfl⟩
  · intro O _ _ _ Vp hAC hF χ L γ hχ χ' L' γ' hχ' j j' hj hj' hm
    rw [hform O Vp hAC hF χ L γ hχ j hj, hform O Vp hAC hF χ' L' γ' hχ' j' hj',
      hR sB Bs s X ρ hO hMC hE O Vp hAC hF χ L γ hχ χ' L' γ' hχ' j j' hj hj' hm]
    have hm' := hB sB Bs s X ρ hO hMC hE O Vp hAC hF χ L γ hχ χ' L' γ' hχ' j j' hj hj' hm
    have hR' := hR sB Bs s X ρ hO hMC hE O Vp hAC hF χ' L' γ' hχ' χ L γ hχ j' j hj' hj hm'
    congr 2
    ext r
    constructor
    · rintro ⟨j₁, h1, h2, h3, rfl⟩
      obtain ⟨j₁', h4, h5, h6, h7⟩ := hA sB Bs s X ρ hO hMC hE O Vp hAC hF χ' L' γ' hχ' χ L γ hχ j' j hj' hj hm' j₁ h1 h2
        (by rw [← hR']; exact_mod_cast h3)
      refine ⟨j₁', h4, h5, ?_, ?_⟩
      · rw [hR']; exact_mod_cast h6
      · exact (hI O Vp hAC hF χ' L' γ' hχ' χ L γ hχ j₁' j₁ h4 h1 h7).symm
    · rintro ⟨j₁', h1, h2, h3, rfl⟩
      obtain ⟨j₁, h4, h5, h6, h7⟩ := hA sB Bs s X ρ hO hMC hE O Vp hAC hF χ L γ hχ χ' L' γ' hχ' j j' hj hj' hm j₁' h1 h2
        (by exact_mod_cast h3)
      exact ⟨j₁, h4, h5, by exact_mod_cast h6, (hI O Vp hAC hF χ L γ hχ χ' L' γ' hχ' j₁ j₁' h4 h1 h7).symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.sup_iso_of_ball_iso (p : ℕ) [Fact p.Prime] (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.MovesTransferToBalls.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.MoveStableOfSupNorm.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.sup_iso_of_ball_symmetry_and_radius p hA (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.chart_move_symmetric p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.radius_preserved_by_move p)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ball_iso_of_one_chart_lift_and_transitivity (p : ℕ) [Fact p.Prime] (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.StrictChartMovesTransferToBalls.{u} p) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartsSameCenterLift.{u} p)
    (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartsBallTransport.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.MovesTransferToBalls.{u} p := by
  intro sB Bs s X ρ hO hMC hE O _ _ _ Vp hAC hF χ L γ hχ χ' L' γ' hχ' j j' hj hj' hm j₁' hj₁' hc hd
  obtain ⟨w, hw, hw', -⟩ := hE O Vp hAC hF χ L γ hχ χ' L' γ' hχ' j j' hj hj' hm
  obtain ⟨jQ, hjQ, hsQ⟩ := hL s X O Vp hAC hF χ' L' γ' hχ' χ L γ hχ j' j hj' hj w hw' hw
  have hm' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsSmallBaseMove Vp Bs X ρ χ j χ jQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.move_of_isSamePoint_right Vp hm hsQ
  obtain ⟨τ₀, hl⟩ := hj.1
  have hr := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.radius_eq_prod_and_lt_one Vp hχ hl hj.2
  have hr1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ l, χ.C.coord l ^ γ l)) < 1 := by rw [hr.1]; exact hr.2
  have hlt : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ'.C j' j₁' : ℝ) < 1 := by
    have h := lt_of_le_of_lt hd hr1
    exact_mod_cast h
  obtain ⟨jQ₁, hjQ₁, hs₁, hcQ, hdQ⟩ :=
    hB s X O Vp hAC hF χ' L' γ' hχ' χ L γ hχ j' j₁' jQ hj' hj₁' hjQ hsQ hc hlt
  obtain ⟨j₁, hj₁, hc₁, hd₁, hm₁⟩ :=
    hI sB Bs s X ρ hO hMC hE O Vp hAC hF χ L γ hχ j jQ hj hjQ hm' jQ₁ hjQ₁ hcQ (hdQ.trans hd)
  exact ⟨j₁, hj₁, hc₁, hd₁, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.move_of_isSamePoint_right Vp hm₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.same_untilt_point_symm χ' χ j₁' jQ₁ hs₁)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ball_iso_of_one_and_transitivity (p : ℕ) [Fact p.Prime] (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.StrictChartMovesTransferToBalls.{u} p) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartsBallTransport.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.MovesTransferToBalls.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ball_iso_of_one_chart_lift_and_transitivity p hI _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.strictChartsSameCenterLift hB

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.BallIsomorphisms
