import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus
import Desingularization.HironakaResolution.Blowup.AffineBlowupChartPreimages
import Desingularization.HironakaResolution.Blowup.BlowupExistence
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus

variable {X : Scheme.{u}} (U : X.affineOpens)

theorem fromSpec_appLE_top (e : ⊤ ≤ U.2.fromSpec ⁻¹ᵁ U.1) :
    U.2.fromSpec.appLE U.1 ⊤ e = (Scheme.ΓSpecIso Γ(X, U.1)).inv := by
  rw [Scheme.Hom.appLE, U.2.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  have : ((eqToHom U.2.fromSpec_preimage_self).op ≫ (homOfLE e).op :
      op (⊤ : (Spec Γ(X, U.1)).Opens) ⟶ op ⊤) = 𝟙 _ := Subsingleton.elim _ _
  rw [this, CategoryTheory.Functor.map_id, Category.comp_id]

theorem comap_fromSpec_eq_specIdealSheaf (I : X.IdealSheafData) :
    I.comap U.2.fromSpec = Desingularization.Blowup.specIdealSheaf (I.ideal U) := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Desingularization.Blowup.specIdealSheaf_ideal_top, Scheme.IdealSheafData.comap_ideal_eq_map_appLE I U.2.fromSpec U
    ⟨⊤, isAffineOpen_top _⟩ U.2.fromSpec_preimage_self.ge, fromSpec_appLE_top]
  rfl

theorem appLE_congr {Y Z : Scheme.{u}} {f g : Y ⟶ Z} (h : f = g) (U : Z.Opens) (V : Y.Opens) (e e') :
    f.appLE U V e = g.appLE U V e' := by
  subst h
  rfl

theorem map_eq_span_singleton_iff_of_bijective {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (hφ : Function.Bijective φ)
    (K : Ideal A) (x : A) : K.map φ = Ideal.span {φ x} ↔ K = Ideal.span {x} := by
  rw [← Set.image_singleton, ← Ideal.map_span]
  constructor
  · intro h
    rw [← Ideal.comap_map_of_bijective φ hφ (I := K), h, Ideal.comap_map_of_bijective φ hφ]
  · rintro rfl
    rfl

theorem isAffineOpen_generatorLocus {W B : Scheme.{u}} (ν : W ⟶ B) (b : B ⟶ X) [IsFinite ν] (I : X.IdealSheafData)
    (hb : Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong b I) (hEC : Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I.comap (ν ≫ b)))
    {a : Γ(X, U.1)} (ha : a ∈ I.ideal U) :
    IsAffineOpen (generatorLocus (I.comap (ν ≫ b)) ((ν ≫ b) ⁻¹ᵁ U.1) ((ν ≫ b).app U.1).hom a) := by
  set fS := U.2.fromSpec with hfS
  have : IsOpenImmersion fS := IsAffineOpen.isOpenImmersion_fromSpec U.2
  have hbU : Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (pullback.snd b fS) (Desingularization.Blowup.specIdealSheaf (I.ideal U)) := by
    have h1 := Desingularization.Blowup.IsBlowupAlongIdealSheaf.pullback_snd_of_isOpenImmersion hb fS
    rw [hfS, comap_fromSpec_eq_specIdealSheaf] at h1
    exact h1
  obtain ⟨e, he⟩ := Desingularization.Blowup.IsBlowupAlongIdealSheaf.exists_iso hbU (Desingularization.Blowup.isBlowupAlongIdealSheaf_affineBlowup_toSpec (I.ideal U))
  let fW := pullback.fst (ν ≫ b) fS
  let sW := pullback.snd (ν ≫ b) fS
  let hW : pullback (ν ≫ b) fS ⟶ Desingularization.Blowup.affineBlowup (I.ideal U) :=
    (pullbackRightPullbackFstIso b fS ν).inv ≫ pullback.snd ν (pullback.fst b fS) ≫ e.hom
  have hcomp : hW ≫ Desingularization.Blowup.AffineBlowup.toSpec (I.ideal U) = sW := by
    simp only [hW, Category.assoc, he, pullbackRightPullbackFstIso_inv_snd_snd, sW]
  have hrange : fW.opensRange = (ν ≫ b) ⁻¹ᵁ U.1 := by
    rw [Scheme.Hom.opensRange_pullbackFst]
    exact congrArg _ U.2.opensRange_fromSpec
  have hL1 : (Desingularization.Blowup.specIdealSheaf (I.ideal U)).comap sW = (I.comap (ν ≫ b)).comap fW := by
    rw [← comap_fromSpec_eq_specIdealSheaf, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      pullback.condition]
  have hcart : Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor
      ((Desingularization.Blowup.specIdealSheaf (I.ideal U)).comap (hW ≫ Desingularization.Blowup.AffineBlowup.toSpec (I.ideal U))) := by
    rw [hcomp, hL1]
    exact Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor.comap_of_isOpenImmersion hEC fW
  have hT : ∀ (V : W.affineOpens) (V' : (pullback (ν ≫ b) fS).affineOpens) (himg : fW ''ᵁ V'.1 = V.1)
      (hVP : V.1 ≤ (ν ≫ b) ⁻¹ᵁ U.1),
      ((Desingularization.Blowup.specIdealSheaf (I.ideal U)).comap (hW ≫ Desingularization.Blowup.AffineBlowup.toSpec (I.ideal U))).ideal V' =
          Ideal.span {Desingularization.Blowup.sectionsRingHom (hW ≫ Desingularization.Blowup.AffineBlowup.toSpec (I.ideal U)) V'.1 a} ↔
        (I.comap (ν ≫ b)).ideal V = Ideal.span {restrict hVP (((ν ≫ b).app U.1).hom a)} := by
    rintro ⟨V₀, hV₀⟩ V' himg hVP
    dsimp only at himg hVP ⊢
    subst himg
    have hle' : V'.1 ≤ fW ⁻¹ᵁ (fW ''ᵁ V'.1) := (Scheme.Hom.preimage_image_eq fW V'.1).ge
    have key : (ν ≫ b).appLE U.1 (fW ''ᵁ V'.1) hVP ≫ fW.appLE (fW ''ᵁ V'.1) V'.1 hle' =
        (Scheme.ΓSpecIso Γ(X, U.1)).inv ≫ sW.appLE ⊤ V'.1 (le_top.trans (Scheme.Hom.preimage_top sW).ge) := by
      rw [Scheme.Hom.appLE_comp_appLE, ← fromSpec_appLE_top U U.2.fromSpec_preimage_self.ge,
        Scheme.Hom.appLE_comp_appLE]
      exact appLE_congr pullback.condition _ _ _ _
    have hsec : Desingularization.Blowup.sectionsRingHom sW V'.1 a =
        (fW.appLE (fW ''ᵁ V'.1) V'.1 hle').hom (restrict hVP (((ν ≫ b).app U.1).hom a)) :=
      (congrArg (fun φ => φ.hom a) key).symm
    rw [hcomp, hL1, Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ fW ⟨_, hV₀⟩ V' hle', hsec]
    have hbij : Function.Bijective (fW.appLE (fW ''ᵁ V'.1) V'.1 hle').hom := by
      rw [← Scheme.Hom.appIso_hom']
      exact ConcreteCategory.bijective_of_isIso _
    exact map_eq_span_singleton_iff_of_bijective _ hbij _ _
  have hCa : IsAffineOpen (Desingularization.Blowup.affineBlowupChart (I.ideal U) ⟨a, ha⟩ ''ᵁ ⊤) :=
    (isAffineOpen_top _).image_of_isOpenImmersion _
  have hO' : IsAffineOpen (hW ⁻¹ᵁ (Desingularization.Blowup.affineBlowupChart (I.ideal U) ⟨a, ha⟩ ''ᵁ ⊤)) := hCa.preimage hW
  have himle : ∀ V' : (pullback (ν ≫ b) fS).Opens, fW ''ᵁ V' ≤ (ν ≫ b) ⁻¹ᵁ U.1 := fun V' => by
    rw [← hrange, ← Scheme.Hom.image_top_eq_opensRange]
    exact Scheme.Hom.image_mono fW le_top
  have hEq : generatorLocus (I.comap (ν ≫ b)) ((ν ≫ b) ⁻¹ᵁ U.1) ((ν ≫ b).app U.1).hom a =
      fW ''ᵁ (hW ⁻¹ᵁ (Desingularization.Blowup.affineBlowupChart (I.ideal U) ⟨a, ha⟩ ''ᵁ ⊤)) := by
    ext w
    constructor
    · intro hw
      obtain ⟨V, hVP, hwV, hV⟩ := (mem_generatorLocus_iff _ _ _).1 hw
      have hVr : V.1 ≤ fW.opensRange := hrange ▸ hVP
      let V' : (pullback (ν ≫ b) fS).affineOpens :=
        ⟨fW ⁻¹ᵁ V.1, V.2.preimage_of_isOpenImmersion fW hVr⟩
      have himg : fW ''ᵁ V'.1 = V.1 := by
        rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
        exact inf_eq_right.2 hVr
      obtain ⟨w', rfl⟩ : w ∈ Set.range fW.base := hVr hwV
      have hc := (hT V V' himg hVP).2 hV
      have hmem := Desingularization.Blowup.mem_opensRange_affineBlowupChart_of_ideal_eq_span (I.ideal U) hW hcart w' ⟨a, ha⟩
        ⟨V', hwV, hc⟩
      refine ⟨w', ?_, rfl⟩
      show hW.base w' ∈ Desingularization.Blowup.affineBlowupChart (I.ideal U) ⟨a, ha⟩ ''ᵁ ⊤
      rw [Scheme.Hom.image_top_eq_opensRange]
      exact hmem
    · rintro ⟨w', hw', rfl⟩
      obtain ⟨_, ⟨V', hV'aff, rfl⟩, hw'V', hV'le⟩ :=
        (pullback (ν ≫ b) fS).isBasis_affineOpens.exists_subset_of_mem_open hw' (hW ⁻¹ᵁ _).2
      let V'' : (pullback (ν ≫ b) fS).affineOpens := ⟨V', hV'aff⟩
      have hc := Desingularization.Blowup.comap_specIdealSheaf_ideal_eq_span (I.ideal U) hW ⟨a, ha⟩ V'' hV'le
      let V : W.affineOpens := ⟨fW ''ᵁ V', hV'aff.image_of_isOpenImmersion fW⟩
      exact (mem_generatorLocus_iff _ _ _).2 ⟨V, himle V', ⟨w', hw'V', rfl⟩, (hT V V'' rfl (himle V')).1 hc⟩
  rw [hEq]
  exact hO'.image_of_isOpenImmersion fW

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus
