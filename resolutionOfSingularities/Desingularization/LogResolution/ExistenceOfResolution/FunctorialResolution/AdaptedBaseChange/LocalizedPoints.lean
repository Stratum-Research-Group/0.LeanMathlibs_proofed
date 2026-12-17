import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.AdaptedStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.UntiltPointsOnOtherCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionLogLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.ChartCompositions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.ValuationRingCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.StabilityConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartResidueMap
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartResidueMapSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.LocalizedPoints
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section

variable {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (h : χ.S)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint (j : χ.S →+* WittVector p O) (hu : IsUnit (j h)) :
    Localization.Away h →+* WittVector p O :=
  IsLocalization.Away.lift h hu

variable {χ h}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint_algebraMap {j : χ.S →+* WittVector p O} (hu : IsUnit (j h)) (a : χ.S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint χ h j hu (algebraMap χ.S (Localization.Away h) a) = j a :=
  IsLocalization.Away.lift_eq h hu a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint_coord {j : χ.S →+* WittVector p O} (hu : IsUnit (j h)) (i : Fin χ.n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint χ h j hu ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ (Localization.Away h)).coord i) = j (χ.C.coord i) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint_algebraMap hu _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint_chart_equation {j : χ.S →+* WittVector p O} (hu : IsUnit (j h)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint χ h j hu ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ (Localization.Away h)).equation p) = j (χ.C.equation p) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_defining χ (Localization.Away h)]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint_algebraMap hu _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint_ν {j : χ.S →+* WittVector p O} (hu : IsUnit (j h)) (i : Fin χ.n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint χ h j hu ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ (Localization.Away h)).logCoordOrOne i) = j (χ.C.logCoordOrOne i) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne
  have e : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ (Localization.Away h)).xs = χ.C.xs := rfl
  rw [e]
  by_cases hi : i ∈ χ.C.xs
  · rw [if_pos hi, if_pos hi]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint_coord hu i
  · rw [if_neg hi, if_neg hi, map_one, map_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.isChartUntiltPoint_localizedPoint (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {j : χ.S →+* WittVector p O} (hu : IsUnit (j h)) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.localizedChart χ h) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint χ h j hu) := by
  obtain ⟨⟨τ, hL⟩, hD⟩ := hj
  show (∃ τ₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ (Localization.Away h)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint χ h j hu) τ₀) ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint χ h j hu ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ (Localization.Away h)).equation p))
  refine ⟨⟨τ, ⟨fun i hi => ?_, hL.2.1, hL.2.2⟩⟩, ?_⟩
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint_coord hu]
    exact hL.1 i hi
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint_chart_equation hu]
    exact hD

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.chartDist_localizedPoint (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {j j' : χ.S →+* WittVector p O} (hu : IsUnit (j h)) (hu' : IsUnit (j' h)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.localizedChart χ h).C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint χ h j hu) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint χ h j' hu') = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' := by
  show _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ (Localization.Away h)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint χ h j hu) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint χ h j' hu') = _
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint_coord hu, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint_coord hu', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint_chart_equation hu', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint_ν hu]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.hasSameCenter_localizedPoint (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {j j' : χ.S →+* WittVector p O} (hu : IsUnit (j h)) (hu' : IsUnit (j' h))
    (hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j') : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint χ h j hu) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint χ h j' hu') := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.hasSameCenter_iff] at hs ⊢
  have e : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap Vp).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint χ h j hu) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap Vp).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint χ h j' hu') := by
    refine IsLocalization.ringHom_ext (Submonoid.powers h) (RingHom.ext fun a => ?_)
    simp only [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint_algebraMap]
    exact hs a
  exact fun s => RingHom.congr_fun e s

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.isImagePoint_localizedPoint {V W : Scheme.{u}} (ρ : V ⟶ W) [IsOpenImmersion ρ] (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (h : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χ ρ).S)
    {j : χ.S →+* WittVector p O} (hu : IsUnit (j h)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage ρ χ j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.localizedChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χ ρ) h) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χ ρ) h j hu) := by
  set jL := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χ ρ) h j hu with hjL
  have hF : jL ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χ ρ) (Localization.Away h)).equation p) = j (χ.C.equation p) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint_chart_equation (χ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χ ρ)) hu
  have hh : Ideal.span {j (χ.C.equation p)} =
      Ideal.span {jL ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χ ρ) (Localization.Away h)).equation p)} := by rw [hF]
  refine ⟨hh, ?_⟩
  set qj := Ideal.quotientMap (Ideal.span {j (χ.C.equation p)}) j
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl))) with hqj
  set qL := Ideal.quotientMap (Ideal.span {jL ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χ ρ) (Localization.Away h)).equation p)}) jL
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl))) with hqL
  have key : qL.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χ ρ) (Localization.Away h) (p := p)) =
      (Ideal.quotEquivOfEq hh).toRingHom.comp qj := by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun s => ?_)
    show qL (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χ ρ) (Localization.Away h) (p := p) (Ideal.Quotient.mk _ s)) =
      (Ideal.quotEquivOfEq hh) (qj (Ideal.Quotient.mk _ s))
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap_mk, hqL, Ideal.quotientMap_mk]
    show _ = (Ideal.quotEquivOfEq hh) (Ideal.Quotient.mk (Ideal.span {j (χ.C.equation p)}) (j s))
    rw [Ideal.quotEquivOfEq_mk]
    exact congrArg (Ideal.Quotient.mk _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.localizedPoint_algebraMap hu s)
  have e2 : Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq hh).toRingHom) ≫ Spec.map (CommRingCat.ofHom qj) =
      Spec.map (CommRingCat.ofHom qL) ≫
        Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χ ρ) (Localization.Away h) (p := p))) := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, key]
    try rfl
  have e3 := e2 =≫ (χ.c ≫ ρ)
  simp only [Category.assoc] at e3
  exact e3

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.LocalizedPoints
