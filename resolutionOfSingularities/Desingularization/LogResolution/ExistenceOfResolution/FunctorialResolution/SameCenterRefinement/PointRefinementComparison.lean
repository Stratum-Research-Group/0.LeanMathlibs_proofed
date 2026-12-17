import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.LogLiftComposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.RelocationToCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.SamePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.MoveLiftProperties
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.TransportConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.UnramifiedUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SameCenterRefinement.Refinements
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.LiftConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.BallStability
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.ChartDistanceCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartResidueMapSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SameCenterRefinement.PointRefinementComparison
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SameCenterRefinement.sameCenter_symm (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {S : Type u} [CommRing S] {j j' : S →+* WittVector p O}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j') : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j' j := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.hasSameCenter_iff] at h ⊢
  exact fun s => (h s).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SameCenterRefinement.sameCenter_trans (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {S : Type u} [CommRing S] {j₁ j₂ j₃ : S →+* WittVector p O}
    (h₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j₁ j₂) (h₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j₂ j₃) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j₁ j₃ := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.hasSameCenter_iff] at h₁ h₂ ⊢
  exact fun s => (h₁ s).trans (h₂ s)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SameCenterRefinement.sameCenter_comp (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {S S' : Type u} [CommRing S] [CommRing S'] (f : S →+* S')
    {j j' : S' →+* WittVector p O} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j') : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp (j.comp f) (j'.comp f) :=
  fun s => h (f s)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SameCenterRefinement.sameCenter_of_sameDominantPoint (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    {j j' : S →+* WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (C.equation p))) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.SameDomain C j j') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j' := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.hasSameCenter_iff]
  intro s
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap_eq_zero_of_mem_span Vp hξ (h.2 s)
  rwa [map_sub, sub_eq_zero] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SameCenterRefinement.samePoint_of_sameDominantPoint {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) {j j' : χ.S →+* WittVector p O}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.SameDomain χ.C j j') : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ χ j j' := by
  have hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver (𝟙 V) χ j χ j' :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.isImagePoint_of_reduction (𝟙 V) χ χ (RingHom.id _) (RingHom.id _) rfl (by simp) j j' h.1
      (fun s => by rw [← h.1]; exact h.2 s)
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.sameUntiltPoint_of_imagePoint_id hI

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SameCenterRefinement.samePoint_of_chartRefinement {V : Scheme.{u}} (χ χ'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (Ψ : χ.S →+* χ''.S)
    (φ : (χ.S ⧸ Ideal.span {χ.C.equation p}) →+* (χ''.S ⧸ Ideal.span {χ''.C.equation p}))
    (hq : φ.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Ψ)
    (hc : χ''.c = Spec.map (CommRingCat.ofHom φ) ≫ χ.c) (w : χ''.S) (hw : IsUnit w)
    (hFF : Ψ (χ.C.equation p) = w * χ''.C.equation p) (j : χ''.S →+* WittVector p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ χ'' (j.comp Ψ) j := by
  have hspan : Ideal.span {j (χ''.C.equation p)} = Ideal.span {(j.comp Ψ) (χ.C.equation p)} := by
    rw [RingHom.comp_apply, hFF, map_mul]
    exact (Ideal.span_singleton_mul_left_unit (hw.map j) _).symm
  have hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver (𝟙 V) χ'' j χ (j.comp Ψ) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.isImagePoint_of_reduction (𝟙 V) χ'' χ Ψ φ hq (by rw [hc, Category.comp_id]) j (j.comp Ψ) hspan
      (fun s => by show j (Ψ s) - j (Ψ s) ∈ _; rw [sub_self]; exact zero_mem _)
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.same_untilt_point_symm χ'' χ j (j.comp Ψ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.sameUntiltPoint_of_imagePoint_id hI)

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.etaleComparison_of_pointRefinement (p : ℕ) [Fact p.Prime] (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SameCenterRefinement.PointRefinement.{u} p) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.PrincipalChartsCenterTransport.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.PrincipalChartsDistanceNonincreasing.{u} p := by
  intro s X O _ _ _ Vp hAC hSF χ₁ χ₂ hπ₁ hπ₂ j₁ j₁' j₂ j₂' hc₁ hc₁' hc₂ hc₂' hP hP' hSC₁ hSC₂ hd
  have hd₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ₁.C j₁ j₁' < 1 := by exact_mod_cast hd
  obtain ⟨χ'', hπ'', Ψ, e, w, φ₁, Φ, φ₂, j, hcoord, hxs, hw, hΨFF, hq₁, hcc₁, hq₂, hcc₂, hcj, hD₁, hD₂⟩ :=
    hR s X O Vp hAC hSF χ₁ χ₂ hπ₁ hπ₂ j₁ j₂ hc₁ hc₂ hP
  have hPj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₁ χ'' j₁ j :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.isSamePoint_trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SameCenterRefinement.samePoint_of_sameDominantPoint χ₁ hD₁) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SameCenterRefinement.samePoint_of_chartRefinement χ₁ χ'' Ψ φ₁ hq₁ hcc₁ w hw hΨFF j)
  obtain ⟨j3, hc3, hP3, hSC3⟩ := hL s X O Vp hAC hSF χ₁ χ'' hπ₁ hπ'' j₁ j₁' j hc₁ hc₁' hcj hPj hSC₁
  obtain ⟨⟨τ₁, hL₁⟩, hξ₁⟩ := hc₁
  obtain ⟨⟨τ₁', hL₁'⟩, hξ₁'⟩ := hc₁'
  obtain ⟨⟨τ₂, hL₂⟩, hξ₂⟩ := hc₂
  obtain ⟨⟨τ₂', hL₂'⟩, hξ₂'⟩ := hc₂'
  obtain ⟨⟨τ, hLj⟩, hξj⟩ := hcj
  obtain ⟨⟨τ3, hL3⟩, hξ3⟩ := hc3
  have hPP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₁ χ₁ (j3.comp Ψ) j₁' :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.isSamePoint_trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SameCenterRefinement.samePoint_of_chartRefinement χ₁ χ'' Ψ φ₁ hq₁ hcc₁ w hw hΨFF j3) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.same_untilt_point_symm _ _ _ _ hP3)
  have hSCC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp (j3.comp Ψ) j₁' :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SameCenterRefinement.sameCenter_trans Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SameCenterRefinement.sameCenter_symm Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SameCenterRefinement.sameCenter_comp Vp Ψ hSC3)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SameCenterRefinement.sameCenter_trans Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SameCenterRefinement.sameCenter_symm Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SameCenterRefinement.sameCenter_of_sameDominantPoint Vp χ₁.C hξ₁ hD₁)) hSC₁)
  have hsub3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.sub_mem_span_of_isSamePoint Vp χ₁ (j3.comp Ψ) j₁' hξ₁' hPP hSCC
  have hspan3 : Ideal.span {(j3.comp Ψ) (χ₁.C.equation p)} = Ideal.span {j₁' (χ₁.C.equation p)} := by
    rw [RingHom.comp_apply, hΨFF, map_mul, Ideal.span_singleton_mul_left_unit (hw.map j3)]
    exact hP3.1.symm
  have hxs' : ∀ i, i ∈ χ''.C.xs ↔ e.symm i ∈ χ₁.C.xs := fun i => by rw [hxs (e.symm i), e.apply_symm_apply]
  have ht : ∀ i, j (χ''.C.coord i) - j₁ (χ₁.C.coord (e.symm i)) ∈ Ideal.span {j₁ (χ₁.C.equation p)} := by
    intro i
    have := hD₁.2 (χ₁.C.coord (e.symm i))
    rw [RingHom.comp_apply, hcoord, e.apply_symm_apply] at this
    rw [← neg_sub]; exact neg_mem this
  have ht' : ∀ i, j3 (χ''.C.coord i) - j₁' (χ₁.C.coord (e.symm i)) ∈ Ideal.span {j₁' (χ₁.C.equation p)} := by
    intro i
    have := hsub3 (χ₁.C.coord (e.symm i))
    rw [hspan3, RingHom.comp_apply, hcoord, e.apply_symm_apply] at this
    exact this
  have hEq : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ''.C j j3 = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ₁.C j₁ j₁' :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.chartDist_eq_of_coords Vp hAC χ''.C χ₁.C e.symm hxs' j j3 j₁ j₁' τ τ3 τ₁ τ₁' hLj hL3 hL₁ hL₁'
      hP3.1.symm ht ht' hSC₁ hd₁
  have hd'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ''.C j j3 < 1 := hEq ▸ hd₁
  obtain ⟨hSCΦ, hle⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartDistFunctoriality Vp χ₂.n χ₂.S χ''.n χ''.S hAC χ₂.C χ''.C Φ j j3 τ τ3 hLj hL3 hSC3 hd''
  obtain ⟨⟨τa, hLa⟩, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.isChartUntiltPoint_comp_logLift Vp χ₂ χ'' Φ j ⟨⟨τ, hLj⟩, hξj⟩
  obtain ⟨⟨τb, hLb⟩, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.isChartUntiltPoint_comp_logLift Vp χ₂ χ'' Φ j3 ⟨⟨τ3, hL3⟩, hξ3⟩
  have hPP2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₂ χ₂ (j3.comp Φ.Φ) j₂' :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.isSamePoint_trans
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.isSamePoint_trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SameCenterRefinement.samePoint_of_chartRefinement χ₂ χ'' Φ.Φ φ₂ hq₂ hcc₂ Φ.v Φ.v_unit Φ.map_relation j3)
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.same_untilt_point_symm _ _ _ _ hP3)) hP'
  have hSCC2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp (j3.comp Φ.Φ) j₂' :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SameCenterRefinement.sameCenter_trans Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SameCenterRefinement.sameCenter_symm Vp hSCΦ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SameCenterRefinement.sameCenter_trans Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SameCenterRefinement.sameCenter_symm Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SameCenterRefinement.sameCenter_of_sameDominantPoint Vp χ₂.C hξ₂ hD₂)) hSC₂)
  have hsub2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.sub_mem_span_of_isSamePoint Vp χ₂ (j3.comp Φ.Φ) j₂' hξ₂' hPP2 hSCC2
  have h1 : ∀ s, j₂ s - (j.comp Φ.Φ) s ∈ Ideal.span {(j.comp Φ.Φ) (χ₂.C.equation p)} := by
    intro s; rw [← hD₂.1]; exact hD₂.2 s
  have h2 : ∀ s, j₂' s - (j3.comp Φ.Φ) s ∈ Ideal.span {(j3.comp Φ.Φ) (χ₂.C.equation p)} := by
    intro s; rw [← neg_sub]; exact neg_mem (hsub2 s)
  have hEq2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ₂.C j₂ j₂' = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ₂.C (j.comp Φ.Φ) (j3.comp Φ.Φ) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartDistIndepOfLift Vp χ₂.n χ₂.S hAC χ₂.C (j.comp Φ.Φ) j₂ (j3.comp Φ.Φ) j₂' τa τ₂ τb τ₂' hLa hL₂ hLb hL₂' h1 h2
      hSCΦ (lt_of_le_of_lt hle hd'')
  rw [hEq2]
  exact hle.trans hEq.le

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SameCenterRefinement.PointRefinementComparison
