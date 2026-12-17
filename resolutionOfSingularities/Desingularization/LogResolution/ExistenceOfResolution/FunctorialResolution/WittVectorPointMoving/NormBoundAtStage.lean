import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.BoundaryNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.ReductionToImagePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.LiftSituation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.NormBoundConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.UntiltPointUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartCovers.ExistsStrictChart
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.ColoredStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.PowerSeriesQuotients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.NormSets
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.ImagePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.LocalFactorization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.MovedCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.PointLift
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.QuotientEvaluation
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TwistedMoveLift.MonomialNorm
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.NormBoundAtStage
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.not_isUnit_moved_monomial {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}}
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) (Jg : χ.S →+* MvPowerSeries (Fin χ.n) (WittVector p O))
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension χ.C j Jg) (ρ : WittVector p O) :
    ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ (χ.C.equation p)}) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ (∏ i, χ.C.coord i ^ χ.C.α i))) := by
  obtain ⟨τ₀, hL⟩ := hj.1
  intro hu
  have hcC : ∀ x, MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ x) = j x := fun x => by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.constantCoeff_powerSeriesEval, hG.1]
  have hu2 := hu.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.quotientEval MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ (χ.C.equation p)))
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.quotientEval_mk, hcC] at hu2
  have hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ (χ.C.equation p))) := by rw [hcC]; exact hj.2
  obtain ⟨c, hc⟩ := hu2.exists_right_inv
  obtain ⟨c', rfl⟩ := Ideal.Quotient.mk_surjective c
  have hm : j (∏ i, χ.C.coord i ^ χ.C.α i) * c' - 1 ∈ Ideal.span {MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ (χ.C.equation p))} := by
    rw [← Ideal.Quotient.eq, map_mul, hc, map_one]
  obtain ⟨-, -, -, -, -, -, hmod, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hd
  have e1 := hmod _ _ hm
  rw [hunit 1 isUnit_one] at e1
  have e2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ (χ.C.equation p))) (j (∏ i, χ.C.coord i ^ χ.C.α i) * c') ≤
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ (χ.C.equation p))) (j (∏ i, χ.C.coord i ^ χ.C.α i)) := by
    rw [mul_comm]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_mul_le Vp _ _ _
  have e3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TwistedMoveLift.untiltNorm_monomial (Vp := Vp) hd χ.C hL
  rw [e1, e3] at e2
  exact absurd (lt_of_le_of_lt e2 hL.2.2) (lt_irrefl _)

end

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.norm_bound_at_stage (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.BallMoveImagePoints.{u} p) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p 1) (e0 : X0.V ⟶ Er.EE)
    (he0 : IsIso e0) (h0π : X0.π = Er.boundaryIdeal.comap e0)
    (h0T : X0.Tm = (Scheme.IdealSheafData.ofIdealTop (Ideal.span {Er.T'})).comap e0) (N : ℕ) (hN : 1 ≤ N)
    (hpi : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor X0.π) {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ρX : X.V ⟶ X0.V) (hXπ : X.π = X0.π.comap ρX)
    (K : X.V.IdealSheafData) (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallAndMoveStable (⟨X0, N, hN, hpi⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p 1) X ρX K)
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Er.EE p) (hχs : χ.IsStrictForRootedSetup Er) (hoi : IsOpenImmersion χ.c) (Tl : χ.S) (hTl : χ.IsLiftOfSection Er.boundaryFunction Tl)
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (hSF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp)
    (j : χ.S →+* WittVector p O) (Jg : χ.S →+* MvPowerSeries (Fin χ.n) (WittVector p O)) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j)
    (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension χ.C j Jg) (l : Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg (j Tl ^ N) (χ.C.equation p))) ⟶ X.V)
    (hl : l ≫ ρX ≫ e0 = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedPoint χ Jg (j Tl ^ N)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.NormBound Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ N) (χ.C.equation p)) (j (χ.C.equation p)) l K := by
  have := he0
  have hloc : IsLocalRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg (j Tl ^ N) (χ.C.equation p)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.isLocalRing_powerSeriesQuotient Vp χ hj hG _
  obtain ⟨τ₀, hL⟩ := hj.1
  have hξ : MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ N) (χ.C.equation p)) = j (χ.C.equation p) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.constantCoeff_powerSeriesEval, hG.1]
  have hcj : (MvPowerSeries.constantCoeff).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ N)) = j := by
    ext x
    simp only [RingHom.comp_apply]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.constantCoeff_powerSeriesEval, hG.1]
  have hπχ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.comap_eq_span_singleton χ Er.boundaryIdeal (∏ i, χ.C.coord i ^ χ.C.α i) hχs.1
  have hπl : X.π.comap l = _root_.Desingularization.Blowup.specIdealSheaf (Ideal.span {(Ideal.Quotient.mk
      (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ N) (χ.C.equation p)}) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ N) (∏ i, χ.C.coord i ^ χ.C.α i)))}) := by
    rw [hXπ, h0π, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, Category.assoc, hl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedPoint,
      Scheme.IdealSheafData.comap_comp, hπχ, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap, Ideal.map_span, Set.image_singleton,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedHom_mk]
  have hz : l.base (IsLocalRing.closedPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg (j Tl ^ N) (χ.C.equation p))) ∈ (X.π.support : Set X.V) := by
    have h1 : (show Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg (j Tl ^ N) (χ.C.equation p))) from
        IsLocalRing.closedPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg (j Tl ^ N) (χ.C.equation p))) ∈ (X.π.comap l).support := by
      rw [hπl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.mem_support_span_singleton_iff]
      show _ ∈ IsLocalRing.maximalIdeal _
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.not_isUnit_moved_monomial Vp χ j Jg hj hG _
    rw [Scheme.IdealSheafData.support_comap] at h1
    exact h1
  obtain ⟨χz, L, γ, hstr, hoiz, hzr, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.exists_strict_chart_with_colors p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartCovers.exists_strict_chart p) s X ⊤ _ trivial hz
  have := hoiz
  obtain ⟨φ, hφ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.exists_factor_of_local l χz hzr
  have hπz := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.comap_eq_span_singleton χz X.π (∏ i, χz.C.coord i ^ χz.C.α i) hstr.2.2.2.2.1
  have hspan : Ideal.span {φ (Ideal.Quotient.mk _ (∏ i, χz.C.coord i ^ χz.C.α i))} =
      Ideal.span {Ideal.Quotient.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ N) (∏ i, χ.C.coord i ^ χ.C.α i))} := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.specIdealSheaf_injective
    rw [← hπl, ← hφ, Scheme.IdealSheafData.comap_comp, hπz, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap, Ideal.map_span,
      Set.image_singleton]
  subst hφ
  have hl' : Spec.map (CommRingCat.ofHom φ) ≫ χz.c ≫ ρX ≫ e0 = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedPoint χ Jg (j Tl ^ N) := by
    rw [← hl, Category.assoc]
  have hLP : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp χ.C ((MvPowerSeries.constantCoeff).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ N))) τ₀ := by rw [hcj]; exact hL
  obtain ⟨jP, hPc, hP1, hP2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.lift_point Vp hAC hSF χz χ.C Jg (j Tl ^ N) φ hspan MvPowerSeries.constantCoeff τ₀ hLP
  have hIP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage (ρX ≫ e0) χz jP χ j := by
    have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.image_point_of_factorization χz χ (ρX ≫ e0) Jg (j Tl ^ N) φ hl' MvPowerSeries.constantCoeff jP hP1 hP2
    rwa [hcj] at h
  have hmove : ∀ (ε : Fin χ.n → O)
      (ψ : MvPowerSeries (Fin χ.n) (WittVector p O) →ₐ[WittVector p O] WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint Vp ε ψ →
      ∃ jQ : χz.S →+* WittVector p O,
        Ideal.span {jQ (χz.C.equation p)} = Ideal.span {ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ N) (χ.C.equation p))} ∧
        (∀ s, Ideal.Quotient.mk _ (jQ s) =
          _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.quotientEval ψ.toRingHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ N) (χ.C.equation p)) (φ (Ideal.Quotient.mk _ s))) ∧
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χz jQ K ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χz jP K := by
    intro ε ψ hψ
    have hLQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.is_lift_of_moved_point Vp χ.C j τ₀ hL Jg hG (j Tl ^ N) ε ψ hψ
    obtain ⟨jQ, hQc, hQ1, hQ2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.lift_point Vp hAC hSF χz χ.C Jg (j Tl ^ N) φ hspan ψ.toRingHom τ₀ hLQ
    have hIQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage (ρX ≫ e0) χz jQ χ (ψ.toRingHom.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ N))) :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.image_point_of_factorization χz χ (ρX ≫ e0) Jg (j Tl ^ N) φ hl' ψ.toRingHom jQ hQ1 hQ2
    obtain ⟨χB, LB, γB, jB, jB', hsB, hoB, hcB, hcB', hiB, hiB', hsc, hdv⟩ :=
      hM Er X0 e0 he0 h0π h0T N hN O Vp hAC hSF χ hχs hoi Tl hTl j Jg hj hG ε ψ hψ
    have hImP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ρX χz jP χB jB := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.image_point_comp ρX e0 χz jP χB jB χ j hIP hiB
    have hImQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ρX χz jQ χB jB' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.image_point_comp ρX e0 χz jQ χB jB' χ _ hIQ hiB'
    have hthr : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j Tl) : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χz jP X.π := by
      rw [hXπ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.untiltIdealNorm_comap_of_image_point Vp ρX X0.π χz jP χB jB hImP, h0π,
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.untiltIdealNorm_comap_of_image_point Vp e0 Er.boundaryIdeal χB jB χ j hiB]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.le_untiltIdealNorm_span Vp χ j Er.boundaryFunction hTl
    have hom : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsSmallBaseMove Vp (⟨X0, N, hN, hpi⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p 1) X ρX χz jP χz jQ :=
      ⟨χB, LB, γB, jB, jB', hsB, hoB, hcB, hcB', hImP, hImQ, hsc,
        lt_of_lt_of_le hdv (pow_le_pow_left₀ (NNReal.coe_nonneg _) hthr N)⟩
    have h := hK.2 O Vp hAC hSF χz L γ hstr χz L γ hstr jP jQ hPc hQc hom
    exact ⟨jQ, hQ1, hQ2, le_of_eq h.symm⟩
  rw [← hξ]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.norm_le_of_ball_points Vp _ K χz φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.chart_quotient_ideal_fg X χz) jP hP1 hP2 hmove

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.NormBoundAtStage
