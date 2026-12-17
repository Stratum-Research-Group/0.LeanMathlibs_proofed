import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.MovedPointDistance
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.ChartCompositions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.LiftSituation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetMovesAndBallTransport
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.StepsOverBaseAndPointTransfer
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.UntiltPointUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.TransportConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartCovers.ExistsStrictChart
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.ColoredStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.PowerSeriesQuotients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.ImagePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.LocalFactorization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.NormBoundAtStage
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.PointLift
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.BallMove
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.chartPullbackIso {X V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (e0 : X ⟶ V) [IsIso e0] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p :=
  ⟨χ.n, χ.S, χ.C, χ.c ≫ inv e0, by have := χ.et; infer_instance⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.spec_quotEquivOfEq_cancel {R : Type u} [CommRing R] {I J : Ideal R} (h : I = J) {Y : Scheme.{u}}
    (f : Spec (CommRingCat.of (R ⧸ I)) ⟶ Y) :
    Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h.symm).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) ≫ f = f := by
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hid : (Ideal.quotEquivOfEq h.symm).toRingHom.comp (Ideal.quotEquivOfEq h).toRingHom =
      RingHom.id _ := by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun s => ?_)
    simp
  rw [hid, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.samePoint_of_imagePoint_iso {X V : Scheme.{u}} (e0 : X ⟶ V) [IsIso e0] (χz : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p)
    (jz : χz.S →+* WittVector p O) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage e0 χz jz χ j) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.chartPullbackIso χ e0) χz j jz := by
  obtain ⟨h, hE⟩ := h
  refine ⟨h.symm, ?_⟩
  have key : Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h.symm).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j ≫ inv e0 =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χz jz := by
    rw [← hE, Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.spec_quotEquivOfEq_cancel h _
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint at key
  rw [Category.assoc] at key
  exact key

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.imagePoint_of_samePoint_iso {X V : Scheme.{u}} (e0 : X ⟶ V) [IsIso e0] (χz : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p)
    (jz : χz.S →+* WittVector p O) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.chartPullbackIso χ e0) χz j jz) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage e0 χz jz χ j := by
  obtain ⟨h, hE⟩ := h
  refine ⟨h.symm, ?_⟩
  have key : Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j ≫ inv e0 =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χz jz := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint
    rw [Category.assoc]
    exact hE
  rw [← key, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.spec_quotEquivOfEq_cancel h _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.ball_move (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.BallMoveImagePoints.{u} p := by
  intro Er X0 e0 he0 h0π h0T N hN O _ _ _ Vp hAC hSF χ hχs hoi Tl hTl j Jg hj hG ε ψ hψ
  have := he0
  have := hoi
  obtain ⟨hcQ, hscQ, hdQ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.moved_chart_point_distance Er χ hχs hTl Vp j Jg hj hG N ε ψ hψ
  have hloc : IsLocalRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg (j Tl ^ N) (χ.C.equation p)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.isLocalRing_powerSeriesQuotient Vp χ hj hG _
  obtain ⟨τ₀, hL⟩ := hj.1
  have hcj : (MvPowerSeries.constantCoeff).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ N)) = j := by
    ext x
    simp only [RingHom.comp_apply]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.constantCoeff_powerSeriesEval, hG.1]
  have hπχ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.comap_eq_span_singleton χ Er.boundaryIdeal (∏ i, χ.C.coord i ^ χ.C.α i) hχs.1
  obtain ⟨l, hldef⟩ : ∃ l : Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg (j Tl ^ N) (χ.C.equation p))) ⟶ X0.V,
      l = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedPoint χ Jg (j Tl ^ N) ≫ inv e0 := ⟨_, rfl⟩
  have hπl : X0.π.comap l = _root_.Desingularization.Blowup.specIdealSheaf (Ideal.span {(Ideal.Quotient.mk
      (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ N) (χ.C.equation p)}) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ N) (∏ i, χ.C.coord i ^ χ.C.α i)))}) := by
    rw [h0π, ← Scheme.IdealSheafData.comap_comp, hldef, Category.assoc, IsIso.inv_hom_id, Category.comp_id, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedPoint,
      Scheme.IdealSheafData.comap_comp, hπχ, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap, Ideal.map_span, Set.image_singleton,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedHom_mk]
  have hz : l.base (IsLocalRing.closedPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg (j Tl ^ N) (χ.C.equation p))) ∈ (X0.π.support : Set X0.V) := by
    have h1 : (show Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg (j Tl ^ N) (χ.C.equation p))) from
        IsLocalRing.closedPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg (j Tl ^ N) (χ.C.equation p))) ∈ (X0.π.comap l).support := by
      rw [hπl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.mem_support_span_singleton_iff]
      show _ ∈ IsLocalRing.maximalIdeal _
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.not_isUnit_moved_monomial Vp χ j Jg hj hG _
    rw [Scheme.IdealSheafData.support_comap] at h1
    exact h1
  obtain ⟨χz, L, γ, hstr, hoiz, hzr, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.exists_strict_chart_with_colors p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartCovers.exists_strict_chart p) 1 X0 ⊤ _ trivial hz
  have := hoiz
  obtain ⟨φ, hφ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.exists_factor_of_local l χz hzr
  have hπz := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.comap_eq_span_singleton χz X0.π (∏ i, χz.C.coord i ^ χz.C.α i) hstr.2.2.2.2.1
  have hspan : Ideal.span {φ (Ideal.Quotient.mk _ (∏ i, χz.C.coord i ^ χz.C.α i))} =
      Ideal.span {Ideal.Quotient.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ N) (∏ i, χ.C.coord i ^ χ.C.α i))} := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.specIdealSheaf_injective
    rw [← hπl, ← hφ, Scheme.IdealSheafData.comap_comp, hπz, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap, Ideal.map_span,
      Set.image_singleton]
  have hl' : Spec.map (CommRingCat.ofHom φ) ≫ χz.c ≫ e0 = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedPoint χ Jg (j Tl ^ N) := by
    rw [← Category.assoc, hφ, hldef, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hLP : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp χ.C ((MvPowerSeries.constantCoeff).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ N))) τ₀ := by
    rw [hcj]; exact hL
  obtain ⟨jP, hPc, hP1, hP2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.lift_point Vp hAC hSF χz χ.C Jg (j Tl ^ N) φ hspan MvPowerSeries.constantCoeff τ₀ hLP
  have hIP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage e0 χz jP χ j := by
    have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.image_point_of_factorization χz χ e0 Jg (j Tl ^ N) φ hl' MvPowerSeries.constantCoeff jP hP1 hP2
    rwa [hcj] at h
  have hπ0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.HasMonomialBoundary (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.chartPullbackIso χ e0) X0.π := by
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (X0.π.comap (χ.c ≫ inv e0)) = _
    rw [h0π, ← Scheme.IdealSheafData.comap_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact hχs.1
  have hSP := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.samePoint_of_imagePoint_iso e0 χz jP χ j hIP
  obtain ⟨jQ, hQc, hSQ, hscPQ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDistance.exists_lift_to_same_sheet p 1 X0 O Vp hAC hSF (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.chartPullbackIso χ e0) χz hπ0
    hstr.2.2.2.2.1 j (ψ.toRingHom.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ N))) jP hj hcQ hPc hSP hscQ
  obtain ⟨-, -, -, -, -, hle1, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hj.2
  have hd1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.chartPullbackIso χ e0).C j (ψ.toRingHom.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ N))) : ℝ) < 1 :=
    lt_of_lt_of_le hdQ (pow_le_one₀ (NNReal.coe_nonneg _) (by exact_mod_cast hle1 _))
  have hdle := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDistance.dist_le_of_same_point p 1 X0 O Vp hAC hSF (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.chartPullbackIso χ e0) χz hπ0 hstr.2.2.2.2.1 j
    (ψ.toRingHom.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ N))) jP jQ hj hcQ hPc hQc hSP hSQ hscQ hscPQ hd1
  refine ⟨χz, L, γ, jP, jQ, hstr, hoiz, hPc, hQc, hIP, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.imagePoint_of_samePoint_iso e0 χz jQ χ _ hSQ, hscPQ, ?_⟩
  exact lt_of_le_of_lt (by exact_mod_cast hdle) hdQ

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.BallMove
