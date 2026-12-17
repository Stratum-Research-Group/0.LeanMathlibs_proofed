import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.JacobianIdealOfImagePoint
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.StrictChartImagePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.PointHomPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.StalkMatrices
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.MinorsUnderPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.PullbackStalkIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.JetNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.PointHoms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.StalkIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.BoundaryComplement
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.StrictChartExistence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RealValuationMaximalIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RealValuationMaximalIdealSupplement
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
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.SeparatingValuation
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.exists_valuation_separating_jacobian (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.ExistsValuationSeparatingJacobian.{u} p := by
  intro Tr κ Er U hH hC x hxF hxZ U0 χ M AA gv τ Tl g hx hD hτ hg
  have hR := hH.2.2.2.2
  have hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupHasJetExponent Er κ.h := hH.2.2.2.1
  have hhN : κ.h + 3 ≤ κ.N := hH.2.1.2.2.1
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
  let wv : Valuation Γ(U.firstOpen.V, U0.1) ℝ≥0 :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation V).comap ((V.subtype).comp (φ.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx)))
  have hwv : ∀ a, wv a = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation V ((φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx a) : V) : FractionRing (_ ⧸ q)) :=
    fun a => rfl
  have hw1 : ∀ a, wv a ≤ 1 := fun a => by rw [hwv]; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation_le_one_iff V _).2 (φ _).2
  have hw0 : ∀ a, wv a = 0 ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx a ∈ q := by
    intro a
    rw [hwv, Valuation.zero_iff, ← hφ0]
    constructor
    · intro h; exact Subtype.ext h
    · intro h; rw [h]; rfl
  let P : PrimeSpectrum Γ(U.firstOpen.V, U0.1) := U0.2.primeIdealOf ⟨_, hx⟩
  have hPiff : ∀ a, a ∈ P.asIdeal ↔ ¬ IsUnit (U.firstOpen.V.presheaf.germ U0.1 _ hx a) := by
    intro a
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.isUnit_germ_iff_not_mem_primeIdealOf hx a, not_not]
  have hpbu : ∀ a, IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx a) ↔ IsUnit (U.firstOpen.V.presheaf.germ U0.1 _ hx a) := by
    intro a
    exact isUnit_map_iff ((U.T2.toBase κ.L').stalkMap x).hom _
  have hP : ∀ a, wv a < 1 ↔ a ∈ P.asIdeal := by
    intro a
    rw [hwv, hφm, hPiff, mem_maximalIdeal, mem_nonunits_iff, hpbu]
  have hπP : U.firstOpen.π.ideal U0 ≤ P.asIdeal := by
    intro a ha
    rw [hPiff]
    have hm : U.firstOpen.V.presheaf.germ U0.1 _ hx a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.stalkIdeal U.firstOpen.π ((U.T2.toBase κ.L').base x) :=
      Ideal.subset_span ⟨U0, hx, a, ha, rfl⟩
    exact (mem_maximalIdeal _).1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.stalkIdeal_le_maximalIdeal_of_mem_support _ hx1Z hm)
  have hπw : ∃ a ∈ U.firstOpen.π.ideal U0, wv a ≠ 0 := by
    by_contra hne
    push Not at hne
    have hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.pullbackStalkIdeal (U.T2.toBase κ.L') U.firstOpen.π x ≤ q := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.pullbackStalkIdeal_eq_map _ _ _ U0 hx, Ideal.map_le_iff_le_comap]
      intro a ha
      exact (hw0 a).1 (hne a ha)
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
  obtain ⟨O, _, _, _, Vp, hAC, hF1, j', hc', hU, hnorm⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.exists_chartUntiltPoint_of_valuation U.firstOpen.V U.firstOpen.str U.firstOpen.π U.firstOpen.B U.firstOpen.crs χ' hstr U0 wv hw1 P hP hπP hπw hPχ
  have hkill : ∀ a ∈ (Er.I.comap U.firstOpenToBase).ideal U0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U0 χ' j' hU a = 0 := by
    intro a ha
    rw [hnorm, (hw0 a).2]
    · rfl
    apply hIq
    have hk : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.pullbackStalkIdeal (U.T2.toBase κ.L') (Er.I.comap U.firstOpenToBase) x := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.pullbackStalkIdeal_eq_map _ _ _ U0 hx]; exact Ideal.mem_map_of_mem _ ha
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.pullbackStalkIdeal_eq_stalkIdeal_comap, ← Scheme.IdealSheafData.comap_comp] at hk
    exact hk
  have hτ0 : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U0 χ' j' hU τ := by
    rw [hnorm]
    exact_mod_cast pos_iff_ne_zero.2 (fun h => hτq ((hw0 τ).1 h))
  have hτ1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U0 χ' j' hU τ < 1 := by
    rw [hnorm]
    exact_mod_cast (hP τ).2 ((hPiff τ).2 (fun hu => (mem_maximalIdeal _).1 hτm ((hpbu τ).2 hu)))
  have htτ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx (U.firstOpen.V.presheaf.map (homOfLE le_top).op (U.firstOpenToBase.appTop Er.boundaryFunction)) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx τ := by
    rw [hτ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.stalkPullback_restrict_top, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.secondTowerToBase, Scheme.Hom.comp_appTop]
    rfl
  have hnt : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp (j' (χ'.C.equation p))
      ((Scheme.ΓSpecIso (CommRingCat.of (WittVector p O ⧸ Ideal.span {j' (χ'.C.equation p)}))).hom
        ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j' ≫ U.firstOpenToBase).appTop Er.boundaryFunction)) : NNReal) : ℝ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U0 χ' j' hU τ := by
    have e1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U0 χ' j' hU (U.firstOpen.V.presheaf.map (homOfLE le_top).op (U.firstOpenToBase.appTop Er.boundaryFunction)) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U0 χ' j' hU τ := by
      rw [hnorm, hnorm, hwv, hwv, htτ]
    rw [← e1]
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.pointHom_restrict_top, Scheme.Hom.comp_appTop]
    rfl
  have hex := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.exists_strict_chart_image_point_of_norm_pos_lt_one Vp hAC hF1 Er U.firstOpenToBase χ' j' hc'
    (by have h := hτ0; rw [← hnt] at h; exact_mod_cast h) (by have h := hτ1; rw [← hnt] at h; exact_mod_cast h)
  obtain ⟨δ, hδ, hδlt⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.exists_mem_jacobianIdeal_of_image_point Er κ.N κ.h (by omega) hhN hE U.firstOpen U.firstOpenToBase _ U0 χ M AA gv τ Tl g hD O Vp hAC hF1
    χ' j' hc' hex hU hkill hτ0 hτ1
  have h' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation V ((φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx τ ^ (κ.h + 1)) : V) : FractionRing (_ ⧸ q)) <
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation V ((φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx δ) : V) : FractionRing (_ ⧸ q)) := by
    rw [← map_pow (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx), ← hwv, ← hwv, map_pow]
    rw [hnorm, hnorm] at hδlt
    exact_mod_cast hδlt
  refine ⟨V, inferInstance, inferInstance, inferInstance, φ, fun a => (hφ0 _).2 (hIq (Ideal.subset_span (hg a))),
    fun h => hτq ((hφ0 _).1 h), ?_⟩
  obtain ⟨y, hy, hyz⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.exists_mem_maximalIdeal_mul_eq_of_realValuation_lt V h'
  rw [hyz]
  refine Ideal.mul_mem_mul hy (Ideal.mem_map_of_mem φ ?_)
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.map_jacobianIdeal]
  exact Ideal.mem_map_of_mem _ hδ

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.SeparatingValuation
