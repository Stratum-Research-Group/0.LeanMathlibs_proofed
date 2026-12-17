import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.RefinementConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomComposition.Composition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.Refinements
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.base_eq_of_isChartOverPoint {s : ℕ} {X X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {f : X'.V ⟶ X.V} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p}
    {L : Fin s → Finset (Fin χ.n)} {χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X'.V p} {L' : Fin s → Finset (Fin χ'.n)} {w' : χ'.Domain} {w : χ.Domain}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartOverAtPoint X X' f χ L χ' L' w' w) : f.base (χ'.c.base w') = χ.c.base w := by
  obtain ⟨-, q, -, -, -, hc, hw, -⟩ := h
  have := congrArg (fun g => g.base w') hc
  simp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.comp_apply] at this
  rw [this, hw]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.isChartOverPoint_trans {s : ℕ} {X₁ X' X'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {f : X'.V ⟶ X₁.V} {g : X''.V ⟶ X'.V}
    {χ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X₁.V p} {L₁ : Fin s → Finset (Fin χ₁.n)} {χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X'.V p} {L' : Fin s → Finset (Fin χ'.n)}
    {χ'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X''.V p} {L'' : Fin s → Finset (Fin χ''.n)} {w₁ : χ₁.Domain} {w' : χ'.Domain} {w'' : χ''.Domain}
    (h₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartOverAtPoint X₁ X' f χ₁ L₁ χ' L' w' w₁) (h₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartOverAtPoint X' X'' g χ' L' χ'' L'' w'' w') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartOverAtPoint X₁ X'' (g ≫ f) χ₁ L₁ χ'' L'' w'' w₁ := by
  obtain ⟨Φ₁, q₁, b₁, hq₁, hb₁, hc₁, hw₁, hs₁, hcol₁⟩ := h₁
  obtain ⟨Φ₂, q₂, b₂, hq₂, hb₂, hc₂, hw₂, hs₂, hcol₂⟩ := h₂
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomComposition.logChartHomComp Φ₁ Φ₂, q₂.comp q₁, b₂.comp b₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine RingHom.ext fun x => ?_
    have e1 := DFunLike.congr_fun hq₁ x
    have e2 := DFunLike.congr_fun hq₂ (Φ₁.Φ x)
    simp only [RingHom.comp_apply] at e1 e2 ⊢
    rw [e1, e2]; rfl
  · refine RingHom.ext fun x => ?_
    have e1 := DFunLike.congr_fun hb₁ x
    have e2 := DFunLike.congr_fun hb₂ (Φ₁.Φ x)
    simp only [RingHom.comp_apply] at e1 e2 ⊢
    rw [e1, e2]; rfl
  · rw [← Category.assoc, hc₂, Category.assoc, hc₁, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  · rw [CommRingCat.ofHom_comp, Spec.map_comp]
    simp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.comp_apply]
    rw [hw₂, hw₁]
  · have := hs₁; have := hs₂
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
    infer_instance
  · intro m
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
    ext x
    have e1 := Set.ext_iff.mp (hcol₁ m) ((Spec.map (CommRingCat.ofHom b₂)) x)
    have e2 := Set.ext_iff.mp (hcol₂ m) x
    simp only [Set.mem_preimage] at e1 e2 ⊢
    exact e1.trans e2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.exists_strict_chart_at (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.StrictEtaleLogChartsExist.{u} p) {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (z : X.V)
    (hz : z ∈ (X.π.support : Set X.V)) :
    ∃ (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (w : χ.Domain),
      χ.IsStrictWithColours X L γ ∧ IsOpenImmersion χ.c ∧ χ.c.base w = z := by
  obtain ⟨χ, L, ho, ⟨w, hw⟩, -, hdp, hdq, hft, hπ, hcol, hT⟩ := hS X.V X.str X.π X.B X.crs ⊤ z trivial hz
  obtain ⟨γ, hαγ, hTm⟩ := hT X.Tm X.r0 X.Tm_inv X.Tm_pow
  refine ⟨χ, L, γ, w, ⟨hdp, hdq, hft, hαγ, hπ, hTm, fun l hl => ?_, hcol⟩, ho, hw⟩
  have h1 := χ.C.α_pos l hl
  rw [hαγ l] at h1
  rcases Nat.eq_zero_or_pos (γ l) with h0 | h0
  · rw [h0, mul_zero] at h1; omega
  · exact h0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.charts_over_morphisms_of_refinements (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.StrictEtaleLogChartsExist.{u} p) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleRefinementAtPoints.{u} p) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.LogRefinementAtPoints.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsCommonChartOverAtPoint.{u} p := by
  intro s X₁ X₂ X' f₁ f₂ hf₁ hf₂ χ₁ L₁ γ₁ h₁ χ₂ L₂ γ₂ h₂ z' hz' w₁ w₂ hw₁ hw₂
  obtain ⟨χ₀, L₀, γ₀, w₀, h₀, ho₀, hw₀⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.exists_strict_chart_at hS X' z' hz'
  obtain ⟨χa, La, γa, wa, φa, ha, hoa, hca, hwa, ha0⟩ :=
    hE s X₁ X' f₁ hf₁ χ₁ L₁ γ₁ h₁ χ₀ L₀ γ₀ h₀ w₀ w₁ (by rw [hw₀]; exact hz') (by rw [hw₀]; exact hw₁)
  have hza : χa.c.base wa = z' := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.base_eq_of_isChartOverPoint ha0
    rw [hw₀] at this; simpa using this
  obtain ⟨χb, Lb, γb, wb, hb, hob, hb1, hba⟩ :=
    hL s X₁ X' f₁ hf₁ χ₁ L₁ γ₁ h₁ χa La γa ha φa hca wa (by rw [hza]; exact hz')
  rw [hwa] at hb1
  have hzb : χb.c.base wb = z' := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.base_eq_of_isChartOverPoint hba
    rw [hza] at this; simpa using this
  obtain ⟨χc, Lc, γc, wc, φc, hc, hoc, hcc, hwc, hcb⟩ :=
    hE s X₂ X' f₂ hf₂ χ₂ L₂ γ₂ h₂ χb Lb γb hb wb w₂ (by rw [hzb]; exact hz') (by rw [hzb]; exact hw₂)
  have hzc : χc.c.base wc = z' := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.base_eq_of_isChartOverPoint hcb
    rw [hzb] at this; simpa using this
  obtain ⟨χd, Ld, γd, wd, hd, hod, hd2, hdc⟩ :=
    hL s X₂ X' f₂ hf₂ χ₂ L₂ γ₂ h₂ χc Lc γc hc φc hcc wc (by rw [hzc]; exact hz')
  rw [hwc] at hd2
  have hzd : χd.c.base wd = z' := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.base_eq_of_isChartOverPoint hdc
    rw [hzc] at this; simpa using this
  refine ⟨χd, Ld, γd, wd, hd, hzd, fun o1 o2 => hod (hoc o2 (hob (hoa o1 ho₀))), ?_, hd2⟩
  simpa only [Category.id_comp] using _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.isChartOverPoint_trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.isChartOverPoint_trans hb1 hcb) hdc

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.Refinements
