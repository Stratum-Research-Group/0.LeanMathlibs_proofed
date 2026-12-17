import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.AdaptedLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.LocalizedPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.UntiltPointsOnOtherCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionLogLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.ChartCompositions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.UntiltIdealNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.ValuationRingCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.StabilityConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.RootedIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.UniquenessOfWindowIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartResidueMapSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.ColorsUnderBaseChange
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.colour_eq_preimage (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p 1) (e0 : X0.V ⟶ Er.EE) (hπ : X0.π = Er.boundaryIdeal.comap e0)
    (n : Fin 1) : X0.B n = e0.base ⁻¹' Er.colorDivisor n := by
  have hU : (⋃ m, X0.B m) = (X0.π.support : Set X0.V) := X0.crs.2.2.2.2.2.2.2.2.2.1
  have h1 : (⋃ m, X0.B m) = X0.B n := by
    ext x
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨m, hm⟩ => Subsingleton.elim m n ▸ hm, fun hx => ⟨n, hx⟩⟩
  rw [← h1, hU, hπ, Scheme.IdealSheafData.support_comap]
  show e0.base ⁻¹' ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootedIdeal Er).support : Set Er.EE) = _
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.support_rootedIdeal_eq]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.untiltIdealNorm_of_strict {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}}
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) (π : V.IdealSheafData)
    (hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (π.comap χ.c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} : Set _)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j π = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ i, χ.C.coord i ^ χ.C.α i)) : ℝ) :=
  le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_le_of_span Vp χ j π _ hπ)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltNorm_le_untiltIdealNorm Vp χ j π (by rw [hπ]; exact Ideal.subset_span rfl))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.adapted_base_change (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.BaseMovesAdapt.{u} p := by
  intro Er X0 e0 hiso hπ hT N _ O _ _ _ Vp _ _ χB LB γB hSt hoi jB jB' hj hj' hsc hdv
  obtain ⟨-, hd2, -, h4, h5, h6, -, h8⟩ := hSt
  have hr : 1 ≤ X0.r0 := by have := X0.r0_ge; omega
  have hπ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (Er.boundaryIdeal.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χB e0).c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χB e0).C.equation p}) (∏ i, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χB e0).C.coord i ^ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χB e0).C.α i)} : Set _) := by
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (Er.boundaryIdeal.comap (χB.c ≫ e0)) = _
    rw [Scheme.IdealSheafData.comap_comp, ← hπ]
    exact h5
  have hTm' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {Er.T'})).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χB e0).c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χB e0).C.equation p}) (∏ i, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χB e0).C.coord i ^ γB i)} : Set _) := by
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {Er.T'})).comap (χB.c ≫ e0)) = _
    rw [Scheme.IdealSheafData.comap_comp, ← hT]
    exact h6
  have hcol : ∀ n, LB n ⊆ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χB e0).C.xs ∧
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χB e0).c ⁻¹' Er.colorDivisor n = ⋃ l ∈ LB n,
        (Spec (CommRingCat.of ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χB e0).S ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χB e0).C.equation p}))).zeroLocus (U := ⊤)
        {(Scheme.ΓSpecIso (CommRingCat.of ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χB e0).S ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χB e0).C.equation p}))).inv (Ideal.Quotient.mk _ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χB e0).C.coord l))} := by
    intro n
    refine ⟨(h8 n).1, ?_⟩
    show (χB.c ≫ e0).base ⁻¹' Er.colorDivisor n = _
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.preimage_comp, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.colour_eq_preimage Er X0 e0 hπ n]
    exact (h8 n).2
  have : IsOpenImmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χB e0).c := by
    show IsOpenImmersion (χB.c ≫ e0)
    infer_instance
  obtain ⟨h, hρ, hStr, Tl0, hTl0, hspan, k, hk, e, v, hv, hTl0eq⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.exists_adapted_localization Er (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χB e0) hd2 hr h4 hπ' hTm' LB hcol Vp jB hj
  have hu : IsUnit (jB h) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.isUnit_of_residueMap_ne_zero Vp hρ
  have hu' : IsUnit (jB' h) := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.isUnit_of_residueMap_ne_zero Vp ?_
    rw [← (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.hasSameCenter_iff Vp jB jB').1 hsc h]
    exact hρ
  set χ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.localizedChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χB e0) h with hχ
  set j := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χB e0) h jB hu with hjd
  set j' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χB e0) h jB' hu' with hjd'
  have hlift : χ.IsLiftOfSection Er.boundaryFunction (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χB e0).S (Localization.Away h) Tl0) := by
    have hΓ : (Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom (χ.c.appTop Er.boundaryFunction) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χB e0) (Localization.Away h) (p := p)
          ((Scheme.ΓSpecIso (CommRingCat.of ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χB e0).S ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χB e0).C.equation p}))).hom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χB e0).c.appTop Er.boundaryFunction)) :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.gammaSpecIso_specMap_global_section _ _
    show (Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom (χ.c.appTop Er.boundaryFunction) = _
    rw [hΓ, hTl0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap_mk]
    rfl
  have hTA : ∀ j₀ : χ.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMonomialOnChart χ j₀ Er.boundaryFunction := by
    intro j₀
    refine ⟨algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χB e0).S (Localization.Away h) Tl0, hlift, k, hk, e, algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χB e0).S (Localization.Away h) v, hv, ?_⟩
    rw [hTl0eq, map_mul, map_pow]
    rfl
  have hnorm : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χB jB X0.π = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j Er.boundaryFunction : ℝ) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.untiltIdealNorm_of_strict Vp χB jB X0.π h5, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.functionNorm_eq_untiltNorm_of_lift Vp χ j hlift]
    have e1 : j (χ.C.equation p) = jB (χB.C.equation p) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint_chart_equation hu
    have e2 : j (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χB e0).S (Localization.Away h) Tl0) = jB Tl0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint_algebraMap hu Tl0
    erw [e1, e2]
    congr 1
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk]
    have := congrArg (Ideal.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χB e0) jB)) hspan
    have q1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χB e0) jB (Ideal.Quotient.mk _ (∏ i, χB.C.coord i ^ χB.C.α i)) =
        Ideal.Quotient.mk _ (jB (∏ i, χB.C.coord i ^ χB.C.α i)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom_mk _ _ _
    have q2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χB e0) jB (Ideal.Quotient.mk _ Tl0) = Ideal.Quotient.mk _ (jB Tl0) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom_mk _ _ _
    rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton] at this
    erw [q1, q2] at this
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.quotientNorm_eq_of_span_eq Vp _ this
  refine ⟨χ, j, j', hStr, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.isChartUntiltPoint_localizedPoint Vp hu hj, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.isChartUntiltPoint_localizedPoint Vp hu' hj', hTA j, hTA j', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.isImagePoint_localizedPoint e0 χB h hu,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.isImagePoint_localizedPoint e0 χB h hu', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.hasSameCenter_localizedPoint Vp hu hu' hsc, ?_⟩
  have e3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χB.C jB jB' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.chartDist_localizedPoint (χ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χB e0) Vp hu hu'
  rw [e3, NNReal.coe_pow, ← hnorm]
  exact hdv.le

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.ColorsUnderBaseChange
