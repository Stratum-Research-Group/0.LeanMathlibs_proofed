import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormMonotonicityAcrossCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.Lifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.ChartIndependence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.NormSets
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependence.SameUntiltPoints
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependence.sameUntiltPoint_symm {V : Scheme.{u}} {χ₁ χ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} {j₁ : χ₁.S →+* WittVector p O}
    {j₂ : χ₂.S →+* WittVector p O} (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₁ χ₂ j₁ j₂) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₂ χ₁ j₂ j₁ := by
  obtain ⟨h, hc⟩ := hS
  refine ⟨h.symm, ?_⟩
  rw [← hc, ← Category.assoc, ← Spec.map_comp]
  have hid : CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom ≫
      CommRingCat.ofHom (Ideal.quotEquivOfEq h.symm).toRingHom = 𝟙 _ := by
    ext x
    rfl
  rw [hid, Spec.map_id, Category.id_comp]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependence.sub_mem_span_of_sameUntiltPoint {V : Scheme.{u}} (χ₁ χ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j₁ : χ₁.S →+* WittVector p O)
    (j₂ : χ₂.S →+* WittVector p O)
    (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₁ χ₂ j₁ j₂) (f : Γ(V, ⊤)) (T1 : χ₁.S) (T2 : χ₂.S) (h1 : χ₁.IsLiftOfSection f T1)
    (h2 : χ₂.IsLiftOfSection f T2) :
    j₁ T1 - j₂ T2 ∈ Ideal.span {j₂ (χ₂.C.equation p)} := by
  obtain ⟨h, hc⟩ := hS
  have hc' : Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ₁ j₁ =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ₂ j₂ := hc
  have e1 := congrArg (fun g => (Scheme.ΓSpecIso
    (CommRingCat.of (WittVector p O ⧸ Ideal.span {j₂ (χ₂.C.equation p)}))).hom (g.appTop f)) hc'
  simp only at e1
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    Scheme.ΓSpecIso_naturality, CommRingCat.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.untiltPoint_global_section_eq_of_lift χ₁ j₁ f T1 h1,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.untiltPoint_global_section_eq_of_lift χ₂ j₂ f T2 h2] at e1
  rw [← Ideal.Quotient.eq, ← e1]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependence.functionNorm_eq_of_sameUntiltPoint (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ₁ χ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (j₁ : χ₁.S →+* WittVector p O)
    (j₂ : χ₂.S →+* WittVector p O) (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₁ χ₂ j₁ j₂) (f : Γ(V, ⊤)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ₁ j₁ f = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ₂ j₂ f := by
  obtain ⟨T1, h1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.exists_lift χ₁ f
  obtain ⟨T2, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.exists_lift χ₂ f
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.functionNorm_eq_of_lift Vp χ₁ j₁ f T1 h1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.functionNorm_eq_of_lift Vp χ₂ j₂ f T2 h2,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_congr_span Vp hS.1]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_congr_mod Vp _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependence.sub_mem_span_of_sameUntiltPoint χ₁ χ₂ j₁ j₂ hS f T1 T2 h1 h2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependence.idealNormWithinTube_of_sameUntiltPoint (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ₁ χ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (j₁ : χ₁.S →+* WittVector p O)
    (j₂ : χ₂.S →+* WittVector p O) (hc1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₁ j₁) (hc2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₂ j₂)
    (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₁ χ₂ j₁ j₂)
    (I : V.IdealSheafData) (T : Γ(V, ⊤)) (N : ℕ) (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormBoundedByFunctionPow Vp χ₁ j₁ I T N) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormBoundedByFunctionPow Vp χ₂ j₂ I T N := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormBoundedByFunctionPow at *
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ideal_norm_chart_independent p V I O Vp χ₁ χ₂ j₁ j₂ hc1 hc2 hS, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependence.functionNorm_eq_of_sameUntiltPoint Vp χ₁ χ₂ j₁ j₂ hS T]
  exact hU

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependence.untiltIdealNorm_eq_zero_of_sameUntiltPoint (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ₁ χ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (j₁ : χ₁.S →+* WittVector p O)
    (j₂ : χ₂.S →+* WittVector p O) (hc1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₁ j₁) (hc2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₂ j₂)
    (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₁ χ₂ j₁ j₂)
    (I : V.IdealSheafData) (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormVanishesAt Vp χ₁ j₁ I) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormVanishesAt Vp χ₂ j₂ I := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormVanishesAt at *
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ideal_norm_chart_independent p V I O Vp χ₁ χ₂ j₁ j₂ hc1 hc2 hS]
  exact hF

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.jet_invariants_chart_independent {p : ℕ} [Fact p.Prime] (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsMonotoneAcrossCharts.{u} p)
    (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiMonotoneAcrossCharts.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantsChartIndependent.{u} p := by
  intro V s π ι B hV I T hπ N h m hN O _ _ _ Vp χ₁ χ₂ j₁ j₂ hs1 hs2 hc1 hc2 ht1 ht2 hS
  have hS' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependence.sameUntiltPoint_symm hS
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependence.functionNorm_eq_of_sameUntiltPoint Vp χ₁ χ₂ j₁ j₂ hS T, fun hU => ?_, fun hF => ?_⟩
  · have hU2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependence.idealNormWithinTube_of_sameUntiltPoint Vp χ₁ χ₂ j₁ j₂ hc1 hc2 hS I T N hU
    obtain ⟨a1, a2⟩ :=
      hG V s π B hV I T hπ N h m hN O Vp χ₁ χ₂ j₁ j₂ hs1 hs2 hc1 hc2 ht1 ht2 hS hU hU2
    obtain ⟨b1, b2⟩ :=
      hG V s π B hV I T hπ N h m hN O Vp χ₂ χ₁ j₂ j₁ hs2 hs1 hc2 hc1 ht2 ht1 hS' hU2 hU
    exact ⟨le_antisymm a1 b1, le_antisymm a2 b2⟩
  · have hF2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependence.untiltIdealNorm_eq_zero_of_sameUntiltPoint Vp χ₁ χ₂ j₁ j₂ hc1 hc2 hS I hF
    exact le_antisymm
      (hP V s π B hV I T hπ m O Vp χ₁ χ₂ j₁ j₂ hs1 hs2 hc1 hc2 ht1 ht2 hS hF hF2)
      (hP V s π B hV I T hπ m O Vp χ₂ χ₁ j₂ j₁ hs2 hs1 hc2 hc1 ht2 ht1 hS' hF2 hF)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependence.SameUntiltPoints
