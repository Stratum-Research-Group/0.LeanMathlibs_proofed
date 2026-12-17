import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.StratificationData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.SeparatingValuation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.StrictChartImagePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.PointHomPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.StalkMatrices
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.MinorsUnderPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.PullbackStalkIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.StalkIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.BoundaryComplement
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.ChartPointsOfPrimes
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.StalkLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.StrictChartExistence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.AffineStructureMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.RingNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.ValuationPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.NormSets
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UncountablePerfectValuation
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RealValuationMaximalIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ValuativeIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.FirstOrderChartPoints
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.untiltRingNorm_eq_one_of_isUnit {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    (ξ : WittVector p O) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) {y : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ} (hy : IsUnit y) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ y = 1 := by
  obtain ⟨u, rfl⟩ := hy
  have h := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ) u.mul_inv
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_mul Vp ξ hC hξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_one Vp ξ hC hξ] at h
  apply le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_le_one Vp ξ hC hξ _)
  calc (1 : ℝ≥0) = _ := h.symm
    _ ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ u := mul_le_of_le_one_right (by positivity) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_le_one Vp ξ hC hξ _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.quotient_norm_quotEquivOfEq {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp)
    {ξ ξ' : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (h : Ideal.span {ξ} = Ideal.span {ξ'}) (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp ξ' (Ideal.quotEquivOfEq h y) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ y := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.quotEquivOfEq_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_congr_span Vp h, (hC ξ hξ).1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.exists_first_order_chart_point : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.ExistsFirstOrderChartPoint.{u} p := by
  intro Tr κ Er U hH hC x hxF hxZ U0 χ M AA gv τ Tl g hx hD hτ hg
  have hR := hH.2.2.2.2
  have hT1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr U.T1 ((Er.idealSupParamPow κ.N).comap U.e0) κ.L κ.Θ1 κ.D1 U.J1 U.K1 := hR.2.2.2.2.2.2.1
  have hMor : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom (U.T1.level κ.L).2 U.firstOpen U.ι := hR.2.2.2.2.2.2.2.2.1
  have hT2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr U.T2 U.I2 κ.L' κ.Θ2 κ.D2 U.J2 U.K2 := hR.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hIfff := hR.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hx1Z : (U.T2.toBase κ.L').base x ∈ (U.firstOpen.π.support : Set U.firstOpen.V) := by
    have h := hxZ
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.tower_boundary_eq_comap hT2 κ.L' le_rfl] at h
    exact _root_.AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap.mp h
  have hπW2 : (U.T2.level κ.L').2.π = (Scheme.IdealSheafData.ofIdealTop (Ideal.span {Er.boundaryFunction})).comap U.secondTowerToBase := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.tower_boundary_eq_comap hT2 κ.L' le_rfl, hMor.1.2.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.tower_boundary_eq_comap hT1 κ.L le_rfl, hR.2.2.1]
    simp only [← Scheme.IdealSheafData.comap_comp]
    rfl
  have hτsI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx τ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.stalkIdeal (U.T2.level κ.L').2.π x := by
    rw [hτ, hπW2]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.germ_globalSection_mem_stalkIdeal_comap U.secondTowerToBase Er.boundaryFunction x
  have hτm : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx τ ∈ maximalIdeal ((U.T2.level κ.L').2.V.presheaf.stalk x) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.stalkIdeal_le_maximalIdeal_of_mem_support _ hxZ hτsI
  obtain ⟨q, hq, hIq, hTq⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.exists_prime_stalkIdeal_le_not_mem (Er.I.comap U.secondTowerToBase) U.Ifff (U.secondTowerToBase.appTop Er.T') hIfff hxF
  have hτq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx τ ∉ q := by
    rw [hτ]
    intro hm
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.boundaryFunction, map_mul, map_pow] at hm
    rcases hq.mem_or_mem hm with h1 | h1
    · exact hTq (hq.mem_of_pow_mem _ h1)
    · have hu : IsUnit ((U.T2.level κ.L').2.V.presheaf.germ ⊤ x trivial (U.secondTowerToBase.appTop Er.w)) :=
        (Er.w_unit.map _).map _
      exact hq.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 hu)
  have hreg : IsRegularLocalRing ((U.T2.level κ.L').2.V.presheaf.stalk x) := (U.T2.level κ.L').2.crs.2.2.2.2.1 x
  have : IsNoetherianRing ((U.T2.level κ.L').2.V.presheaf.stalk x) := inferInstance
  obtain ⟨V, hDV, φ, hφ0, hφm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.exists_dvr_hom_ker_eq_prime q _ hτm hτq
  obtain ⟨W, hWa, hxW, hWsub⟩ := exists_isAffineOpen_mem_and_subset (X := (U.T2.level κ.L').2.V) (x := x)
    (U := (U.T2.toBase κ.L') ⁻¹ᵁ U0.1) hx
  let W' : (U.T2.level κ.L').2.V.affineOpens := ⟨W, hWa⟩
  let wW : Valuation Γ((U.T2.level κ.L').2.V, W) ℝ≥0 :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation V).comap ((V.subtype).comp (φ.comp ((U.T2.level κ.L').2.V.presheaf.germ W x hxW).hom))
  have hwW : ∀ a, wW a = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation V ((φ ((U.T2.level κ.L').2.V.presheaf.germ W x hxW a) : V) : FractionRing (_ ⧸ q)) :=
    fun a => rfl
  have hwW1 : ∀ a, wW a ≤ 1 := fun a => by rw [hwW]; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation_le_one_iff V _).2 (φ _).2
  have hpW : ((p : ℕ) : Γ((U.T2.level κ.L').2.V, W)) ∈ (U.T2.level κ.L').2.π.ideal W' := (U.T2.level κ.L').2.crs.2.2.2.2.2.1 W'
  have hwWp : wW ((p : ℕ) : Γ((U.T2.level κ.L').2.V, W)) < 1 := by
    rw [hwW]
    refine (hφm _).2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.stalkIdeal_le_maximalIdeal_of_mem_support _ hxZ (Ideal.subset_span ⟨W', hxW, _, hpW, rfl⟩))
  obtain ⟨O, _, _, _, Vp, hAC, hF1, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.existsUncountablePerfectValuation.{u} p
  have hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp
  obtain ⟨ξ, hξ, ηW, hηW⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.exists_untilt_point_of_valuation O Vp hAC hF1 Γ((U.T2.level κ.L').2.V, W) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.structureMapOnAffine (U.T2.level κ.L').2.str W')
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.structureMapOnAffine_finiteType _ W' (U.T2.level κ.L').2.crs.2.1) wW hwW1 hwWp
  have hunitV : ∀ z : (U.T2.level κ.L').2.V.presheaf.stalk x, IsUnit z →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation V ((φ z : V) : FractionRing (_ ⧸ q)) = 1 := by
    intro z hz
    have hu : IsUnit ((φ z : V) : FractionRing (_ ⧸ q)) := ((hz.map φ).map V.subtype)
    have h1 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation_le_one_iff V _).2 (φ z).2
    obtain ⟨w, hw⟩ := hz.map φ
    have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation V ((φ z : V) : FractionRing (_ ⧸ q)) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation V (((w⁻¹ : Vˣ) : V) : FractionRing (_ ⧸ q)) = 1 := by
      rw [← map_mul, ← MulMemClass.coe_mul, ← hw, Units.mul_inv, OneMemClass.coe_one, map_one]
    apply le_antisymm h1
    calc (1 : ℝ≥0) = _ := h2.symm
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation_le_one_iff V _).2 (w⁻¹ : Vˣ).1.2)
  obtain ⟨φ1, hφ1, hsurj⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.exists_stalk_lift W' hxW ηW (fun a ha => by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.isUnit_of_untiltRingNorm_eq_one Vp ξ hCy hξ _ ?_
    rw [hηW, hwW]; exact hunitV _ ha)
  have hnφ : ∀ z, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ (φ1 z) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation V ((φ z : V) : FractionRing (_ ⧸ q)) := by
    intro z
    obtain ⟨a, s, hs, hz⟩ := hsurj z
    have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ (φ1 z) * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ (ηW s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ (ηW a) := by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_mul Vp ξ hCy hξ, ← hφ1, ← hφ1, ← map_mul, hz]
    have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation V ((φ z : V) : FractionRing (_ ⧸ q)) *
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation V ((φ ((U.T2.level κ.L').2.V.presheaf.germ W x hxW s) : V) : FractionRing (_ ⧸ q)) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation V ((φ ((U.T2.level κ.L').2.V.presheaf.germ W x hxW a) : V) : FractionRing (_ ⧸ q)) := by
      rw [← map_mul, ← MulMemClass.coe_mul, ← map_mul, hz]
    rw [hηW, hηW] at h1
    have hs1 : wW s = 1 := by rw [hwW]; exact hunitV _ hs
    rw [hs1, mul_one] at h1
    rw [← hwW, ← hwW, hs1, mul_one] at h2
    rw [h1, h2]
  have hz0 : ∀ z, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ (φ1 z) = 0 ↔ z ∈ q := by
    intro z
    rw [hnφ, Valuation.zero_iff, ← hφ0]
    constructor
    · intro h; exact Subtype.ext h
    · intro h; rw [h]; rfl
  let ηU0 : Γ(U.firstOpen.V, U0.1) →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ := φ1.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx)
  let P : PrimeSpectrum Γ(U.firstOpen.V, U0.1) := U0.2.primeIdealOf ⟨_, hx⟩
  have hPiff : ∀ a, a ∈ P.asIdeal ↔ ¬ IsUnit (U.firstOpen.V.presheaf.germ U0.1 _ hx a) := by
    intro a
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.isUnit_germ_iff_not_mem_primeIdealOf hx a, not_not]
  have hpbu : ∀ a, IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx a) ↔ IsUnit (U.firstOpen.V.presheaf.germ U0.1 _ hx a) := by
    intro a
    exact isUnit_map_iff ((U.T2.toBase κ.L').stalkMap x).hom _
  have hP : ∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ (ηU0 a) < 1 ↔ a ∈ P.asIdeal := by
    intro a
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ (φ1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx a)) < 1 ↔ _
    rw [hnφ, hφm, hPiff, mem_maximalIdeal, mem_nonunits_iff, hpbu]
  have hπP : U.firstOpen.π.ideal U0 ≤ P.asIdeal := by
    intro a ha
    rw [hPiff]
    have hm : U.firstOpen.V.presheaf.germ U0.1 _ hx a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.stalkIdeal U.firstOpen.π ((U.T2.toBase κ.L').base x) :=
      Ideal.subset_span ⟨U0, hx, a, ha, rfl⟩
    exact (mem_maximalIdeal _).1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.stalkIdeal_le_maximalIdeal_of_mem_support _ hx1Z hm)
  have hπw : ∃ a ∈ U.firstOpen.π.ideal U0, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ (ηU0 a) ≠ 0 := by
    by_contra hne
    push Not at hne
    have hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.pullbackStalkIdeal (U.T2.toBase κ.L') U.firstOpen.π x ≤ q := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.pullbackStalkIdeal_eq_map _ _ _ U0 hx, Ideal.map_le_iff_le_comap]
      intro a ha
      exact (hz0 _).1 (hne a ha)
    apply hτq
    apply hle
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.pullbackStalkIdeal_eq_stalkIdeal_comap, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.tower_boundary_eq_comap hT2 κ.L' le_rfl]
    exact hτsI
  obtain ⟨χ', L, -, hx1r, -, -, -, -, hπs, hL, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.strict_charts_exist p U.firstOpen.V U.firstOpen.str U.firstOpen.π U.firstOpen.B
    U.firstOpen.crs U0.1 _ hx hx1Z
  have hstr : χ'.IsStrict U.firstOpen.π U.firstOpen.B := ⟨hπs, fun n => ⟨L n, (hL n).1, (hL n).2⟩⟩
  have hPχ : U0.2.fromSpec.base P ∈ Set.range χ'.c.base := by
    convert hx1r using 1
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.isAffineOpen_coe U0).fromSpec_primeIdealOf ⟨_, hx⟩
  obtain ⟨j', hj', hU, hξj, hpt⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.exists_chart_untilt_point_of_prime U.firstOpen.V U.firstOpen.str U.firstOpen.π U.firstOpen.B U.firstOpen.crs χ' hstr U0 O Vp hAC hF1 ξ hξ
    ηU0 P hP hπP hπw hPχ
  let φ0 : (U.T2.level κ.L').2.V.presheaf.stalk x →+* (WittVector p O ⧸ Ideal.span {j' (χ'.C.equation p)}) :=
    (Ideal.quotEquivOfEq hξj).toRingHom.comp φ1
  have hφ0pt : ∀ s, φ0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U0 χ' j' hU s := by
    intro s; rw [hpt]; rfl
  have hloc : IsLocalHom φ0 := by
    refine ⟨fun z hz => ?_⟩
    have hz' : IsUnit (φ1 z) := (isUnit_map_iff (Ideal.quotEquivOfEq hξj) _).1 hz
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.untiltRingNorm_eq_one_of_isUnit Vp ξ hCy hξ hz'
    rw [hnφ] at h1
    by_contra hnu
    have h2 := (hφm z).2 ((mem_maximalIdeal _).2 hnu)
    rw [h1] at h2
    exact lt_irrefl _ h2
  have hφ0I : ∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.IsGermOfIdealSection (U.T2.level κ.L').2.V (Er.I.comap U.secondTowerToBase) x a → φ0 a = 0 := by
    intro a ha
    have hq' : a ∈ q := hIq (Ideal.subset_span ha)
    have h0 : φ1 a = 0 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_eq_zero_iff Vp ξ hN hξ _).1 ((hz0 a).2 hq')
    show (Ideal.quotEquivOfEq hξj) (φ1 a) = 0
    rw [h0, map_zero]
  have hτ0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U0 χ' j' hU τ ≠ 0 := by
    rw [← hφ0pt]
    intro h0
    have h1 : φ1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx τ) = 0 := by
      have h2 : (Ideal.quotEquivOfEq hξj) (φ1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx τ)) = 0 := h0
      exact (map_eq_zero_iff _ (Ideal.quotEquivOfEq hξj).injective).1 h2
    exact hτq ((hz0 _).1 (by rw [h1]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_zero Vp ξ hCy hξ))
  have hτu : ¬ IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U0 χ' j' hU τ) := by
    rw [← hφ0pt]
    intro hu
    exact (mem_maximalIdeal _).1 hτm (hloc.map_nonunit _ hu)
  have htτ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx (U.firstOpen.V.presheaf.map (homOfLE le_top).op (U.firstOpenToBase.appTop Er.boundaryFunction)) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx τ := by
    rw [hτ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.stalkPullback_restrict_top, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.secondTowerToBase, Scheme.Hom.comp_appTop]
    rfl
  have hqn : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp (j' (χ'.C.equation p))
      ((Scheme.ΓSpecIso (CommRingCat.of (WittVector p O ⧸ Ideal.span {j' (χ'.C.equation p)}))).hom
        ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j' ≫ U.firstOpenToBase).appTop Er.boundaryFunction)) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation V ((φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx τ) : V) : FractionRing (_ ⧸ q)) := by
    have hq1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp (j' (χ'.C.equation p))
        ((Scheme.ΓSpecIso (CommRingCat.of (WittVector p O ⧸ Ideal.span {j' (χ'.C.equation p)}))).hom
          ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j' ≫ U.firstOpenToBase).appTop Er.boundaryFunction)) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp (j' (χ'.C.equation p))
          (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U0 χ' j' hU (U.firstOpen.V.presheaf.map (homOfLE le_top).op (U.firstOpenToBase.appTop Er.boundaryFunction))) := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.pointHom_restrict_top, Scheme.Hom.comp_appTop]
      rfl
    rw [hq1, ← hφ0pt, htτ]
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp (j' (χ'.C.equation p)) ((Ideal.quotEquivOfEq hξj) (φ1 _)) = _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.quotient_norm_quotEquivOfEq Vp hCy hξ hξj, hnφ]
  have hex := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.exists_strict_chart_image_point_of_norm_pos_lt_one Vp hAC hF1 Er U.firstOpenToBase χ' j' hj'
    (by rw [hqn]; exact pos_iff_ne_zero.2 (fun h => hτq ((hz0 _).1 (by rw [hnφ]; exact h))))
    (by rw [hqn]; exact (hφm _).2 hτm)
  exact ⟨O, inferInstance, inferInstance, inferInstance, Vp, hAC, hF1, χ', j', hj', hex, hU, hτ0, hτu, φ0, hloc,
    hφ0pt, hφ0I⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.FirstOrderChartPoints
