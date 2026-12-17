import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompatibleCharts.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.RegularStalksAndZeroLoci
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.ClosureOfImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.EtaleCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.EtaleLiftsOfStandardSmooth
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.StandardSmoothNeighborhoods
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.GeometricCompatibleCharts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.specMap_globalSections_eq {R T : Type u} [CommRing R] [CommRing T] (φ : R →+* T) (a : Γ(Spec (CommRingCat.of R), ⊤)) :
    (Scheme.ΓSpecIso (CommRingCat.of T)).hom ((Spec.map (CommRingCat.ofHom φ)).appTop a) =
      φ ((Scheme.ΓSpecIso (CommRingCat.of R)).hom a) := by
  exact congrArg (fun g => g.hom a) (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.zeroLocus_unit_mul {X : Scheme.{u}} (v t : Γ(X, ⊤)) (hv : IsUnit v) :
    X.zeroLocus (U := ⊤) {v * t} = X.zeroLocus (U := ⊤) {t} := by
  ext x
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.mem_zeroLocus_global_section_iff, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.mem_zeroLocus_global_section_iff, map_mul, IsUnit.mul_iff]
  simp [hv.map (X.presheaf.germ ⊤ x trivial).hom]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.globalSections_comp_apply {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) (x : Γ(Z, ⊤)) :
    (a ≫ b).appTop x = a.appTop (b.appTop x) := by
  rw [Scheme.Hom.comp_appTop]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.geometric_compatible_charts (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompatibleCharts.GeometricCompatibleCharts.{u} p := by
  intro E E₁ f hf _ O _ _ _ Vp χ₁ j₁ χ j hs₁ hs hc₁ hc hT₁ hT himg
  obtain ⟨hsm, ⟨v1, hv1, hfT'⟩, ⟨v2, hv2, hfT⟩, -⟩ := hf
  obtain ⟨h0, himg'⟩ := himg
  have := χ.et
  have : Smooth f := hsm
  have : IsLocalRing (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ hc.2
  let qmj : (χ.S ⧸ Ideal.span {χ.C.equation p}) →+* WittVector p O ⧸ Ideal.span {j (χ.C.equation p)} :=
    Ideal.quotientMap _ j ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl)))
  let zA : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})) ⟶ pullback f χ.c :=
    pullback.lift (Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h0).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ₁ j₁)
      (Spec.map (CommRingCat.ofHom qmj)) (by rw [Category.assoc, himg']; rfl)
  obtain ⟨B, _, _, _, ιB, β, hιB, hιBh, hβ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.exists_standardSmooth_open_nhds (pullback.snd f χ.c) zA
  let g1 := ιB ≫ pullback.fst f χ.c
  let u : B := (Scheme.ΓSpecIso (CommRingCat.of B)).hom (g1.appTop (↑hv2.unit⁻¹ : Γ(E₁.EE, ⊤)))
  have hu : IsUnit u := ((hv2.unit⁻¹).isUnit.map g1.appTop.hom).map _
  obtain ⟨S₁, _, φ, e, ũ, k, ψ, hψC, hψ, hũ, heũ, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.exists_etale_lift_of_standardSmooth (Ideal.span {χ.C.equation p}) B u hu
  let C₁ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChart χ.C ψ hψ
  have hFF : C₁.equation p = φ (χ.C.equation p) := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChart_specialFiberEquation, ← hψC]; rfl
  have hspan : Ideal.span {C₁.equation p} = (Ideal.span {χ.C.equation p}).map φ := by
    rw [Ideal.map_span, Set.image_singleton, hFF]
  let θe : B ≃+* (S₁ ⧸ Ideal.span {C₁.equation p}) := e.symm.trans (Ideal.quotEquivOfEq hspan).symm
  let c : Spec (CommRingCat.of (S₁ ⧸ Ideal.span {C₁.equation p})) ⟶ E₁.EE :=
    Spec.map (RingEquiv.toCommRingCatIso θe).hom ≫ g1
  have hc_et : Etale c := by infer_instance
  let χ₁' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E₁.EE p := { n := χ.n + k, S := S₁, C := C₁, c := c, et := hc_et }
  have hle : Ideal.span {χ.C.equation p} ≤ (Ideal.span {χ₁'.C.equation p}).comap φ := by
    rw [show χ₁'.C = C₁ from rfl, hspan]
    exact Ideal.le_comap_map
  have hθalg : θe.toRingHom.comp (algebraMap _ B) = Ideal.quotientMap _ φ hle := by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun s => ?_)
    have h1 : e.symm (algebraMap _ B (Ideal.Quotient.mk _ s)) = Ideal.Quotient.mk _ (φ s) :=
      e.symm_apply_eq.mpr (he s).symm
    simp only [RingHom.comp_apply, Ideal.quotientMap_mk]
    change (Ideal.quotEquivOfEq hspan).symm (e.symm _) = _
    rw [h1, Ideal.quotEquivOfEq_symm, Ideal.quotEquivOfEq_mk]
  have hsq : Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ φ hle)) ≫ χ.c = c ≫ f := by
    simp only [c, g1, Category.assoc, pullback.condition]
    rw [← Category.assoc ιB, hιBh, ← Category.assoc, ← Spec.map_comp]
    congr 2
    ext x
    exact (RingHom.congr_fun hθalg x).symm
  have hβalg : β.comp (algebraMap _ B) = qmj := by
    have h1 : Spec.map (CommRingCat.ofHom (β.comp (algebraMap _ B))) = Spec.map (CommRingCat.ofHom qmj) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, ← hιBh, ← Category.assoc, hβ]
      exact pullback.lift_snd _ _ _
    exact congrArg CommRingCat.Hom.hom (Spec.map_inj.mp h1)
  let η : χ₁'.S →+* WittVector p O ⧸ Ideal.span {j (χ.C.equation p)} :=
    β.comp (e.toRingHom.comp (Ideal.Quotient.mk _))
  refine ⟨χ₁', φ, Fin.castAddEmb k, hle, k, ψ, η, ?_, ?_, ?_, hψC, ?_, rfl, ?_, ?_, hsq, ?_, ?_⟩
  · have hpi : E₁.boundaryIdeal = E.boundaryIdeal.comap f := by
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.boundaryIdeal]
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.comap_global_ideal_eq_map, Ideal.map_span, Set.image_singleton]
      congr 1
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.boundaryFunction, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.boundaryFunction, hfT, Ideal.span_singleton_mul_left_unit hv2]
    refine ⟨?_, fun n => ?_⟩
    · change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (E₁.boundaryIdeal.comap c) = _
      rw [hpi, ← Scheme.IdealSheafData.comap_comp, ← hsq, Scheme.IdealSheafData.comap_comp,
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.affine_ideal_comap_span_eq _ _ _ hs.1, Ideal.quotientMap_mk]
      show (Ideal.span {Ideal.Quotient.mk (Ideal.span {C₁.equation p}) (φ (∏ i, χ.C.coord i ^ χ.C.α i))} :
          Set (S₁ ⧸ Ideal.span {C₁.equation p})) =
        (Ideal.span {Ideal.Quotient.mk (Ideal.span {C₁.equation p}) (∏ i, C₁.coord i ^ C₁.α i)} : Set _)
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChart_monomial, ← hψC]
      rfl
    · obtain ⟨L, hL, hcol⟩ := hs.2 n
      refine ⟨L.map (Fin.castAddEmb k), Finset.map_subset_map.mpr hL, ?_⟩
      have hcol1 : E₁.colorDivisor n = f.base ⁻¹' (E.colorDivisor n) := by
        ext x
        simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.colorDivisor, Set.mem_preimage]
        rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.mem_zeroLocus_pullback_section_iff, hfT', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.zeroLocus_unit_mul _ _ hv1]
      ext x
      have key : ∀ l, (Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ φ hle))).base x ∈
          (Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).zeroLocus (U := ⊤)
            {(Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).inv (Ideal.Quotient.mk _ (χ.C.coord l))} ↔
          x ∈ (Spec (CommRingCat.of (S₁ ⧸ Ideal.span {C₁.equation p}))).zeroLocus (U := ⊤)
            {(Scheme.ΓSpecIso (CommRingCat.of (S₁ ⧸ Ideal.span {C₁.equation p}))).inv
              (Ideal.Quotient.mk _ (C₁.coord (Fin.castAdd k l)))} := by
        intro l
        have ht : C₁.coord (Fin.castAdd k l) = φ (χ.C.coord l) := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChart_coordinate_castAdd, ← hψC]; rfl
        rw [← Set.mem_preimage, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.preimage_zeroLocus_spec_map, Ideal.quotientMap_mk, ht]
      rw [hcol1, Set.mem_preimage, Set.mem_preimage]
      change (c ≫ f).base x ∈ _ ↔ _
      rw [← hsq, Scheme.Hom.comp_apply, ← Set.mem_preimage, hcol]
      simp only [Set.mem_iUnion, Finset.mem_map, exists_prop]
      constructor
      · rintro ⟨l, hl, hx⟩
        exact ⟨_, ⟨l, hl, rfl⟩, (key l).mp hx⟩
      · rintro ⟨_, ⟨l, hl, rfl⟩, hx⟩
        exact ⟨l, hl, (key l).mpr hx⟩
  · intro j₁'
    obtain ⟨Tl, hTl, kk, hkk, r, w, hw, hTlw⟩ := hT
    refine ⟨φ Tl * ũ, ?_, Fin.castAdd k kk, Finset.mem_map_of_mem _ hkk, r, φ w * ũ, (hw.map φ).mul hũ, ?_⟩
    · have hTg : E₁.boundaryFunction = ↑hv2.unit⁻¹ * f.appTop E.boundaryFunction := by
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.boundaryFunction, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.boundaryFunction, hfT, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
      have hA1 : (Scheme.ΓSpecIso (CommRingCat.of (S₁ ⧸ Ideal.span {C₁.equation p}))).hom
          (c.appTop (↑hv2.unit⁻¹ : Γ(E₁.EE, ⊤))) = Ideal.Quotient.mk _ ũ := by
        rw [show c = Spec.map (CommRingCat.ofHom (θe : B →+* _)) ≫ g1 from rfl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.globalSections_comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.specMap_globalSections_eq]
        change (Ideal.quotEquivOfEq hspan).symm (e.symm u) = _
        rw [show e.symm u = Ideal.Quotient.mk _ ũ from e.symm_apply_eq.mpr heũ.symm, Ideal.quotEquivOfEq_symm,
          Ideal.quotEquivOfEq_mk]
      have hA2 : (Scheme.ΓSpecIso (CommRingCat.of (S₁ ⧸ Ideal.span {C₁.equation p}))).hom
          (c.appTop (f.appTop E.boundaryFunction)) = Ideal.Quotient.mk _ (φ Tl) := by
        rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.globalSections_comp_apply, ← hsq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.globalSections_comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.specMap_globalSections_eq, hTl, Ideal.quotientMap_mk]
      change (Scheme.ΓSpecIso _).hom (c.appTop E₁.boundaryFunction) = _
      rw [hTg, map_mul, map_mul, hA1, hA2, ← map_mul, mul_comm]
    · change φ Tl * ũ = C₁.coord (Fin.castAdd k kk) ^ r * (φ w * ũ)
      have ht : C₁.coord (Fin.castAdd k kk) = φ (χ.C.coord kk) := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChart_coordinate_castAdd, ← hψC]; rfl
      rw [ht, hTlw, map_mul, map_pow, mul_assoc]
  · algebraize [ψ]
    exact RingHom.formallyEtale_algebraMap.2 inferInstance
  · intro i
    change φ (χ.C.coord i) = C₁.coord (Fin.castAdd k i)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChart_coordinate_castAdd, ← hψC]
    rfl
  · intro i
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChart_exponent_castAdd χ.C ψ hψ i
  · exact hFF.symm
  · refine RingHom.ext fun s => ?_
    simp only [η, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [he s]
    exact (RingHom.congr_fun hβalg (Ideal.Quotient.mk _ s)).trans (Ideal.quotientMap_mk)
  · intro j₁' hj₁' hφj
    have hq' : Ideal.span {χ₁'.C.equation p} ≤ (Ideal.span {j₁' (χ₁'.C.equation p)}).comap j₁' :=
      (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl))
    have hj'FF : j₁' (χ₁'.C.equation p) = j (χ.C.equation p) := by
      change j₁' (C₁.equation p) = _
      rw [hFF, ← RingHom.comp_apply, hφj]
    have h : Ideal.span {j₁' (χ₁'.C.equation p)} = Ideal.span {j₁ (χ₁.C.equation p)} := by rw [hj'FF, h0]
    have h'' : Ideal.span {j (χ.C.equation p)} = Ideal.span {j₁' (χ₁'.C.equation p)} := by rw [hj'FF]
    refine ⟨h, ?_⟩
    have hring : CommRingCat.ofHom (θe : B →+* _) ≫ CommRingCat.ofHom (Ideal.quotientMap _ j₁' hq') =
        CommRingCat.ofHom β ≫ CommRingCat.ofHom (Ideal.quotEquivOfEq h'').toRingHom := by
      ext b
      obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (e.symm b)
      have hb : b = e (Ideal.Quotient.mk _ x) := by rw [hx, RingEquiv.apply_symm_apply]
      subst hb
      have h1 : β (e (Ideal.Quotient.mk _ x)) = Ideal.Quotient.mk _ (j₁' x) := (RingHom.congr_fun hj₁' x).symm
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
      rw [h1]
      change Ideal.quotientMap _ j₁' hq' ((Ideal.quotEquivOfEq hspan).symm (e.symm (e _))) = _
      rw [RingEquiv.symm_apply_apply, Ideal.quotEquivOfEq_symm, Ideal.quotEquivOfEq_mk, Ideal.quotientMap_mk]
      simp [Ideal.quotEquivOfEq_mk]
    have hid : (Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h'').toRingHom)) ≫
        Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h0).toRingHom) = 𝟙 _ := by
      rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_id]
      congr 1
      ext y
      simp [Ideal.quotEquivOfEq_mk]
    have hring' : Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ j₁' hq')) ≫
        Spec.map (CommRingCat.ofHom (θe : B →+* _)) ≫ ιB ≫ pullback.fst f χ.c =
        Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h'').toRingHom) ≫ Spec.map (CommRingCat.ofHom β) ≫
          ιB ≫ pullback.fst f χ.c := by
      rw [← Category.assoc, ← Spec.map_comp, hring, Spec.map_comp, Category.assoc]
    have hβ' : Spec.map (CommRingCat.ofHom β) ≫ ιB ≫ pullback.fst f χ.c =
        Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h0).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ₁ j₁ := by
      rw [← Category.assoc, hβ, pullback.lift_fst]
    have hcdef : χ₁'.c = Spec.map (CommRingCat.ofHom (θe : B →+* _)) ≫ ιB ≫ pullback.fst f χ.c := rfl
    rw [hcdef, hring', hβ', ← Category.assoc, ← Category.assoc, hid, Category.id_comp]
    rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.GeometricCompatibleCharts
