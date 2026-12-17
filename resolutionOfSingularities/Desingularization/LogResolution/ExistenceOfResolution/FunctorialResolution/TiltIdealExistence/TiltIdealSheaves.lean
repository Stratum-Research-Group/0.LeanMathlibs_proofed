import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.GlobalIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.IntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IdealIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IdealIntegralClosureSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntegralClosurePowIdealSheaf
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntegralOverIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.TiltIdealSheaves
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.map_integralClosureIdeal_le {A B : Type u} [CommRing A] [CommRing B] (ψ : A →+* B) (K : Ideal A) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureIdeal K).map ψ ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureIdeal (K.map ψ) :=
  Ideal.map_le_iff_le_comap.2 fun x hx => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.mem_integralClosureIdeal_iff _ _).2 (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.mem_integralClosureIdeal_iff K x).1 hx).map ψ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.valuation_le_sup_of_mem_span {O ι : Type u} [CommRing O] (v : Valuation O ℝ≥0) (hv1 : ∀ x, v x ≤ 1)
    (T : Finset ι) (f : ι → O) {a : O} (ha : a ∈ Ideal.span (f '' (T : Set ι))) :
    v a ≤ T.sup fun t => v (f t) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, ht, rfl⟩ := hx
    exact Finset.le_sup (f := fun t => v (f t)) ht
  | zero => rw [map_zero]; exact zero_le
  | add x y _ _ hx hy => exact (v.map_add x y).trans (max_le hx hy)
  | smul a x _ hx =>
    rw [smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left zero_le (hv1 _)).trans hx

variable {p : ℕ} [hp : Fact p.Prime]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.tiltIdeal {S : Type u} [CommRing S] (T' : Finset S) : Ideal (S ⧸ Ideal.span {((p : ℕ) : S)}) :=
  Ideal.span ((Ideal.Quotient.mk _) '' (T' : Set S))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.tiltIdealSheaf {S : Type u} [CommRing S] (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) (T' : Finset S) :
    tb.Vb.X.IdealSheafData :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosurePow ((_root_.Desingularization.Blowup.specIdealSheaf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.tiltIdeal (p := p) T')).comap tb.e.hom) 1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.isIntegrallyClosed_tiltIdealSheaf {S : Type u} [CommRing S] (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) (T' : Finset S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdealSheaf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.tiltIdealSheaf tb T') := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.isIntegrallyClosed_integralClosurePow_one _

end

section

open AlgebraicGeometry CategoryTheory NNReal

variable {p : ℕ} [hp : Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.tiltPoint_comp_iso {S : Type u} [CommRing S] (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) {O : Type u} [CommRing O] [CharP O p]
    [PerfectRing O p] (τb : (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* O) :
    tb.point τb ≫ tb.e.hom = Spec.map (CommRingCat.ofHom τb) := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt.point]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.tiltPoint_globalSections_comp {S : Type u} [CommRing S] (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) {O : Type u} [CommRing O]
    [CharP O p] [PerfectRing O p] (τb : (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* O) (r : S ⧸ Ideal.span {((p : ℕ) : S)}) :
    (Scheme.ΓSpecIso (CommRingCat.of O)).hom ((tb.point τb).appTop (tb.e.hom.appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (S ⧸ Ideal.span {((p : ℕ) : S)}))).inv r))) = τb r := by
  have h : (Scheme.ΓSpecIso (CommRingCat.of (S ⧸ Ideal.span {((p : ℕ) : S)}))).inv ≫ tb.e.hom.appTop ≫
      (tb.point τb).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of O)).hom = CommRingCat.ofHom τb := by
    rw [← Category.assoc tb.e.hom.appTop, ← Scheme.Hom.comp_appTop, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.tiltPoint_comp_iso, Scheme.ΓSpecIso_naturality,
      Iso.inv_hom_id_assoc]
  have := congrArg (fun f => f.hom r) h
  simpa using this

end

section

open AlgebraicGeometry CategoryTheory NNReal

variable {p : ℕ} [hp : Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.idealNormAt_tiltIdealSheaf {S : Type u} [CommRing S] (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) (T' : Finset S) {O : Type u} [CommRing O]
    [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (τb : (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp (tb.point τb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.tiltIdealSheaf tb T') =
      ((T'.sup fun t => Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb t) : ℝ≥0) : ℝ) := by
  classical
  haveI : IsAffine tb.Vb.X := IsAffine.of_isIso tb.e.hom
  set ρ := tb.point τb with hρ
  set I0 := _root_.Desingularization.Blowup.specIdealSheaf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.tiltIdeal (p := p) T') with hI0
  set I' := I0.comap tb.e.hom with hI'
  have hJ : (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.tiltIdealSheaf tb T').comap ρ).ideal ⟨⊤, isAffineOpen_top _⟩) =
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureIdeal ((I'.ideal ⟨⊤, isAffineOpen_top _⟩) ^ 1)).map ρ.appTop.hom := by
    rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_top_eq_map_appTop]
    rfl
  have hI'eq : I'.ideal ⟨⊤, isAffineOpen_top _⟩ =
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.tiltIdeal (p := p) T').map (Scheme.ΓSpecIso (CommRingCat.of (S ⧸ Ideal.span {((p : ℕ) : S)}))).inv.hom).map
        tb.e.hom.appTop.hom := by
    rw [hI', _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_top_eq_map_appTop, hI0, _root_.Desingularization.Blowup.specIdealSheaf_ideal_top]
  have hmapIb : (((((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.tiltIdeal (p := p) T').map
      (Scheme.ΓSpecIso (CommRingCat.of (S ⧸ Ideal.span {((p : ℕ) : S)}))).inv.hom).map
        tb.e.hom.appTop.hom).map ρ.appTop.hom).map (Scheme.ΓSpecIso (CommRingCat.of O)).hom.hom) =
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.tiltIdeal (p := p) T').map τb := by
    simp only [Ideal.map_map]
    congr 1
    ext r
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.tiltPoint_globalSections_comp tb τb r
  have hspan : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.tiltIdeal (p := p) T').map τb =
      Ideal.span ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) '' (T' : Set S)) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.tiltIdeal, Ideal.map_span, Set.image_image]
    rfl
  have hv1 : ∀ x, Vp.v x ≤ 1 := Vp.le_one
  have hup : ∀ a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.tiltIdealSheaf tb T').comap ρ),
      Vp.v a ≤ T'.sup fun t => Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb t) := by
    rintro _ ⟨x, hx, rfl⟩
    have hx2 : x ∈ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.tiltIdealSheaf tb T').comap ρ).ideal ⟨⊤, isAffineOpen_top _⟩ := hx
    rw [hJ] at hx2
    have hx3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.map_integralClosureIdeal_le ρ.appTop.hom _ hx2
    have hx4 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsIntegralOverIdeal (Ideal.map ρ.appTop.hom (I'.ideal ⟨⊤, isAffineOpen_top _⟩ ^ 1)) x :=
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.mem_integralClosureIdeal_iff _ _).1 hx3
    rw [pow_one, hI'eq] at hx4
    have hx5 := hx4.map (Scheme.ΓSpecIso (CommRingCat.of O)).hom.hom
    rw [hmapIb, hspan] at hx5
    show Vp.v ((Scheme.ΓSpecIso (CommRingCat.of O)).hom.hom x) ≤ _
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.valuation_le_of_integralDependence Vp.v hv1 (fun a ha => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.valuation_le_sup_of_mem_span Vp.v hv1 T' _ ha) hx5
  have hlow : ∀ t ∈ T', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.tiltIdealSheaf tb T').comap ρ) := by
    intro t ht
    refine ⟨ρ.appTop (tb.e.hom.appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (S ⧸ Ideal.span {((p : ℕ) : S)}))).inv (Ideal.Quotient.mk _ t))), ?_,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.tiltPoint_globalSections_comp tb τb _⟩
    show _ ∈ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.tiltIdealSheaf tb T').comap ρ).ideal ⟨⊤, isAffineOpen_top _⟩
    rw [hJ]
    apply Ideal.mem_map_of_mem
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.le_integralClosureIdeal
    rw [pow_one, hI'eq]
    apply Ideal.mem_map_of_mem
    apply Ideal.mem_map_of_mem
    exact Ideal.subset_span ⟨t, ht, rfl⟩
  have hG : IsGreatest ((fun a : O => (Vp.v a : ℝ)) '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.tiltIdealSheaf tb T').comap ρ))
      ((T'.sup fun t => Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb t) : ℝ≥0) : ℝ) := by
    constructor
    · by_cases hne : T'.Nonempty
      · obtain ⟨t, ht, he⟩ := Finset.exists_mem_eq_sup T' hne (fun t => Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb t))
        exact ⟨_, hlow t ht, by rw [he]⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        refine ⟨0, ?_, by simp⟩
        refine ⟨0, ?_, map_zero _⟩
        exact zero_mem _
    · rintro _ ⟨a, ha, rfl⟩
      exact_mod_cast hup a ha
  exact hG.csSup_eq

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.TiltIdealSheaves
