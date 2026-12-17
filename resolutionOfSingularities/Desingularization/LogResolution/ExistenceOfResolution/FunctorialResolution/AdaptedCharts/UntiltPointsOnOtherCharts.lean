import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.SpanSingletonComaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.RelocationToCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.UniquenessOfWindowIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.UntiltPointsOnOtherCharts
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.gammaSpecIso_specMap_global_section {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (x : Γ(Spec (CommRingCat.of R), ⊤)) :
    (Scheme.ΓSpecIso (CommRingCat.of S)).hom ((Spec.map (CommRingCat.ofHom φ)).appTop x) =
      φ ((Scheme.ΓSpecIso (CommRingCat.of R)).hom x) := by
  have := congrArg (fun g => g.hom x) (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at this
  exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.exists_lift {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (f : Γ(V, ⊤)) : ∃ Tl, χ.IsLiftOfSection f Tl := by
  obtain ⟨Tl, h⟩ := Ideal.Quotient.mk_surjective
    ((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom (χ.c.appTop f))
  exact ⟨Tl, h.symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.quotientMap_eq_of_lift {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) {f : Γ(V, ⊤)} {Tl : χ.S}
    (h : χ.IsLiftOfSection f Tl) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j ((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom (χ.c.appTop f)) =
      Ideal.Quotient.mk _ (j Tl) := by
  have h' : (Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom (χ.c.appTop f) =
      Ideal.Quotient.mk _ Tl := h
  rw [h', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom_mk]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.functionNorm_eq_untiltNorm_of_lift (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    {f : Γ(V, ⊤)} {Tl : χ.S} (h : χ.IsLiftOfSection f Tl) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j f = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j Tl) := by
  have hs : {r | ∃ Tl' : χ.S, χ.IsLiftOfSection f Tl' ∧ r = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j Tl')} =
      {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j Tl)} := by
    ext r
    constructor
    · rintro ⟨Tl', h', rfl⟩
      rw [Set.mem_singleton_iff, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.quotientMap_eq_of_lift χ j h', ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.quotientMap_eq_of_lift χ j h]
    · rintro rfl
      exact ⟨Tl, h, rfl⟩
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm
  rw [hs, csSup_singleton]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.mem_zeroLocus_comp {A : Type u} [CommRing A] {V : Scheme.{u}} (g : Spec (CommRingCat.of A) ⟶ V)
    (x : Spec (CommRingCat.of A)) (f : Γ(V, ⊤)) :
    g.base x ∈ V.zeroLocus (U := ⊤) {f} ↔
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom (g.appTop f) ∈ (show PrimeSpectrum A from x).asIdeal := by
  have h1 : g.base x ∈ V.zeroLocus (U := ⊤) {f} ↔ x ∈ (Spec (CommRingCat.of A)).zeroLocus (U := ⊤) {g.appTop f} := by
    simp only [Scheme.mem_zeroLocus_iff, Set.mem_singleton_iff, forall_eq]
    rw [← Scheme.preimage_basicOpen_top]
    rfl
  have h2 : ({g.appTop f} : Set Γ(Spec (CommRingCat.of A), ⊤)) =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv '' {(Scheme.ΓSpecIso (CommRingCat.of A)).hom (g.appTop f)} := by
    rw [Set.image_singleton]
    simp
  rw [h1, h2, Spec_zeroLocus_eq_zeroLocus]
  exact (PrimeSpectrum.mem_zeroLocus (show PrimeSpectrum A from x) _).trans Set.singleton_subset_iff

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.exists_closed_point_in_zeroLocus_of_functionNorm_lt_one (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (f : Γ(V, ⊤)) (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j f < 1) :
    ∃ x : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})),
      (∀ y, y ⤳ x) ∧ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base x ∈ V.zeroLocus (U := ⊤) {f} := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ hj.2
  refine ⟨IsLocalRing.closedPoint _, fun y => IsLocalRing.specializes_closedPoint y, ?_⟩
  obtain ⟨Tl, hTl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.exists_lift χ f
  refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.mem_zeroLocus_comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) (IsLocalRing.closedPoint _) f).2 ?_
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltPoint_eq, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.gammaSpecIso_specMap_global_section, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.quotientMap_eq_of_lift χ j hTl]
  show _ ∈ IsLocalRing.maximalIdeal _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isUnit_iff_quotientNorm_eq_one Vp _ hj.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.functionNorm_eq_untiltNorm_of_lift Vp χ j hTl]
  exact ne_of_lt hf

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.exists_untilt_point_on_other_chart (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (hSF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp) {V : Scheme.{u}} (f : Γ(V, ⊤))
    (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j' : χ'.S →+* WittVector p O) (hj' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ' j') (h0 : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ' j' f)
    (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ' j' f < 1) (x : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {j' (χ'.C.equation p)})))
    (hsp : ∀ y, y ⤳ x) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) [IsOpenImmersion χ.c] (hx : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j').base x ∈ Set.range χ.c.base)
    (hgen : Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} =
      Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom (χ.c.appTop f)}) :
    ∃ j : χ.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ' χ j' j := by
  have hrange : Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j').base ⊆ Set.range χ.c.base := by
    rintro _ ⟨y, rfl⟩
    exact ((hsp y).map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j').base.hom.continuous).mem_open (IsOpenImmersion.isOpen_range χ.c) hx
  set l := IsOpenImmersion.lift χ.c (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j') hrange with hl
  have hfac : l ≫ χ.c = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j' := IsOpenImmersion.lift_fac _ _ _
  set η₀ := (Spec.preimage l).hom with hη₀
  have hP : Spec.map (CommRingCat.ofHom η₀) ≫ χ.c = Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ' j')) ≫ χ'.c := by
    rw [hη₀, CommRingCat.ofHom_hom, Spec.map_preimage, hfac]
    rfl
  obtain ⟨Tl', hTl'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.exists_lift χ' f
  have hη : η₀ ((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom (χ.c.appTop f)) =
      Ideal.Quotient.mk _ (j' Tl') := by
    have := congrArg (fun g => (Scheme.ΓSpecIso (CommRingCat.of (WittVector p O ⧸ Ideal.span {j' (χ'.C.equation p)}))).hom
      (g.appTop f)) hP
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, CommRingCat.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.gammaSpecIso_specMap_global_section,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.gammaSpecIso_specMap_global_section] at this
    rw [this, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.quotientMap_eq_of_lift χ' j' hTl']
  have hspan : Ideal.span {η₀ (Ideal.Quotient.mk _ (∏ i, χ.C.coord i ^ χ.C.α i))} =
      Ideal.span {Ideal.Quotient.mk (Ideal.span {j' (χ'.C.equation p)}) (j' Tl')} := by
    have := congrArg (Ideal.map η₀) hgen
    rwa [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton, hη] at this
  have hna' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp _ (η₀ (Ideal.Quotient.mk _ (∏ i, χ.C.coord i ^ χ.C.α i))) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ' j' f := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.quotientNorm_eq_of_span_eq Vp _ hspan, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.functionNorm_eq_untiltNorm_of_lift Vp χ' j' hTl']
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (η₀ (Ideal.Quotient.mk _ (∏ i, χ.C.coord i ^ χ.C.α i)))
  have hna : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ'.C.equation p)) a = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ' j' f := by rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, ha, hna']
  obtain ⟨j₀, hCh₀, hsp₀, hj₀⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_chart_point_lift p V χ O Vp hAC hSF (j' (χ'.C.equation p)) hj'.2 η₀ ⟨a, ha, hna ▸ h0, hna ▸ h1⟩
  refine ⟨j₀, hCh₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.same_untilt_point_symm χ χ' j₀ j' ⟨hsp₀, ?_⟩⟩
  have hring : (Ideal.quotEquivOfEq hsp₀).toRingHom.comp (Ideal.quotientMap (Ideal.span {j₀ (χ.C.equation p)}) j₀
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl)))) = η₀ := by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun s => ?_)
    simp only [RingHom.comp_apply, Ideal.quotientMap_mk, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      Ideal.quotEquivOfEq_mk]
    exact hj₀ s
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hring]
  exact hP

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.UntiltPointsOnOtherCharts
