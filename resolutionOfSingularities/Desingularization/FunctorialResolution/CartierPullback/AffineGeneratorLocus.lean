import Desingularization.FunctorialResolution.CartierPullback.GeneratorLocus
import Desingularization.HironakaResolution.Blowup.AffineBlowupChartPreimages
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Desingularization.Blowup

universe u

namespace Desingularization.FunctorialResolution.CartierPullback

variable {X : Scheme.{u}} (U : X.affineOpens)

theorem fromSpec_appLE_top (e : ⊤ ≤ U.2.fromSpec ⁻¹ᵁ U.1) :
    U.2.fromSpec.appLE U.1 ⊤ e = (Scheme.ΓSpecIso Γ(X, U.1)).inv := by
  have h1 := IsAffineOpen.fromSpec_app_self (X := X) (U := U.1) U.2
  rw [Scheme.Hom.appLE, h1, Category.assoc, ← Functor.map_comp]
  convert Category.comp_id _
  exact (Spec Γ(X, U.1)).presheaf.map_id _

theorem comap_fromSpec_eq_specIdealSheaf (I : X.IdealSheafData) :
    I.comap U.2.fromSpec = Desingularization.Blowup.specIdealSheaf (I.ideal U) := by
  have : IsOpenImmersion U.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec U.2
  have hpre := IsAffineOpen.fromSpec_preimage_self (X := X) (U := U.1) U.2
  have e0 : ⊤ ≤ U.2.fromSpec ⁻¹ᵁ U.1 := hpre.ge
  have h1 := Scheme.IdealSheafData.comap_ideal_eq_map_appLE I U.2.fromSpec U ⟨⊤, isAffineOpen_top _⟩ e0
  rw [fromSpec_appLE_top U e0] at h1
  rw [Desingularization.Blowup.specIdealSheaf_eq_ofIdealTop]
  have h2 : ∀ K : (Spec Γ(X, U.1)).IdealSheafData,
      K = Scheme.IdealSheafData.ofIdealTop (K.ideal ⟨⊤, isAffineOpen_top _⟩) := by
    intro K
    rw [← Scheme.IdealSheafData.equivOfIsAffine_symm_apply, ← Scheme.IdealSheafData.equivOfIsAffine_apply]
    exact (Scheme.IdealSheafData.equivOfIsAffine.symm_apply_apply K).symm
  refine (h2 _).trans ?_
  exact congrArg Scheme.IdealSheafData.ofIdealTop h1

theorem appLE_congr {Y Z : Scheme.{u}} {f g : Y ⟶ Z} (h : f = g) (U : Z.Opens) (V : Y.Opens) (e e') :
    f.appLE U V e = g.appLE U V e' := by
  subst h
  rfl

theorem map_eq_span_singleton_iff {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (hφ : Function.Bijective φ)
    (K : Ideal A) (x : A) : K.map φ = Ideal.span {φ x} ↔ K = Ideal.span {x} := by
  have hs : Ideal.span {φ x} = (Ideal.span {x}).map φ := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [hs]
  constructor
  · intro h
    rw [← Ideal.comap_map_of_bijective φ hφ (I := K), h, Ideal.comap_map_of_bijective φ hφ]
  · intro h
    rw [h]

private theorem isAffineOpen_generatorLocus_of_lift {W Y : Scheme.{u}} (g : W ⟶ X) (I : X.IdealSheafData)
    (j : Y ⟶ W) [IsOpenImmersion j] (h : Y ⟶ affineBlowup (I.ideal U)) [IsAffineHom h]
    (hcomp : (h ≫ AffineBlowup.toSpec (I.ideal U)) ≫ U.2.fromSpec = j ≫ g)
    (hrange : j.opensRange = g ⁻¹ᵁ U.1)
    (hEC : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (I.comap g))
    {a : Γ(X, U.1)} (ha : a ∈ I.ideal U) :
    IsAffineOpen (generatorLocus (I.comap g) (g ⁻¹ᵁ U.1) (g.app U.1).hom a) := by
  have : IsOpenImmersion U.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec U.2
  have hJ : I.comap U.2.fromSpec = specIdealSheaf (I.ideal U) := comap_fromSpec_eq_specIdealSheaf U I
  have hL : (specIdealSheaf (I.ideal U)).comap (h ≫ AffineBlowup.toSpec (I.ideal U)) = (I.comap g).comap j := by
    rw [← hJ, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hcomp]
  have hnzd : IsLocallyGeneratedByNonZeroDivisor
      ((specIdealSheaf (I.ideal U)).comap (h ≫ AffineBlowup.toSpec (I.ideal U))) := by
    rw [hL]; exact IsLocallyGeneratedByNonZeroDivisor.comap_of_isOpenImmersion hEC _
  have hpre := IsAffineOpen.fromSpec_preimage_self (X := X) (U := U.1) U.2
  have e0 : ⊤ ≤ U.2.fromSpec ⁻¹ᵁ U.1 := hpre.ge
  have key : ∀ (V' : Y.Opens) (hle : j ''ᵁ V' ≤ g ⁻¹ᵁ U.1),
      sectionsRingHom (h ≫ AffineBlowup.toSpec (I.ideal U)) V' a =
        (j.appIso V').hom.hom (restrict hle ((g.app U.1).hom a)) := by
    intro V' hle
    have e1 : V' ≤ j ⁻¹ᵁ (j ''ᵁ V') := (j.preimage_image_eq V').ge
    have hmor : ∀ e2, U.2.fromSpec.appLE U.1 ⊤ e0 ≫ (h ≫ AffineBlowup.toSpec (I.ideal U)).appLE ⊤ V' e2 =
        g.appLE U.1 (j ''ᵁ V') hle ≫ j.appLE (j ''ᵁ V') V' e1 := by
      intro e2
      rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
      exact appLE_congr hcomp _ _ _ _
    have hΓ : (Scheme.ΓSpecIso (CommRingCat.of Γ(X, U.1))).inv = U.2.fromSpec.appLE U.1 ⊤ e0 :=
      (fromSpec_appLE_top U e0).symm
    rw [sectionsRingHom_apply, hΓ, ← CommRingCat.comp_apply, hmor,
      Scheme.Hom.appIso_hom', CommRingCat.comp_apply]
    rfl
  have idl : ∀ (V' : Y.affineOpens) (hle : j ''ᵁ V'.1 ≤ g ⁻¹ᵁ U.1),
      ((specIdealSheaf (I.ideal U)).comap (h ≫ AffineBlowup.toSpec (I.ideal U))).ideal V' =
          Ideal.span {sectionsRingHom (h ≫ AffineBlowup.toSpec (I.ideal U)) V'.1 a} ↔
        (I.comap g).ideal ⟨j ''ᵁ V'.1, V'.2.image_of_isOpenImmersion j⟩ =
          Ideal.span {restrict hle ((g.app U.1).hom a)} := by
    intro V' hle
    rw [hL, Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, key V'.1 hle]
    let e := (j.appIso V'.1).commRingCatIsoToRingEquiv
    have hc : ∀ K : Ideal Γ(W, j ''ᵁ V'.1),
        Ideal.comap (j.appIso V'.1).inv.hom K = Ideal.map (j.appIso V'.1).hom.hom K :=
      fun K => Ideal.comap_symm (f := e) (I := K)
    rw [hc]
    exact map_eq_span_singleton_iff _ e.bijective _ _
  have hC : IsAffineOpen (affineBlowupChart (I.ideal U) ⟨a, ha⟩ ''ᵁ ⊤) :=
    (isAffineOpen_top _).image_of_isOpenImmersion _
  have hO : IsAffineOpen (j ''ᵁ (h ⁻¹ᵁ (affineBlowupChart (I.ideal U) ⟨a, ha⟩ ''ᵁ ⊤))) :=
    (hC.preimage h).image_of_isOpenImmersion j
  convert hO using 1
  ext w
  rw [SetLike.mem_coe, mem_generatorLocus]
  constructor
  · rintro ⟨V, hVP, hwV, hid⟩
    have hwr : w ∈ j.opensRange := by rw [hrange]; exact hVP hwV
    obtain ⟨y, rfl⟩ : w ∈ Set.range j := hwr
    obtain ⟨V', hV'aff, hyV', hV'le⟩ :=
      (Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens Y)) (show y ∈ j ⁻¹ᵁ V.1 from hwV)
    have hle1 : j ''ᵁ V' ≤ V.1 := by
      rintro _ ⟨y', hy', rfl⟩
      exact hV'le hy'
    have hle : j ''ᵁ V' ≤ g ⁻¹ᵁ U.1 := hle1.trans hVP
    have hid' := ideal_eq_span_restrict (L := I.comap g) (V := V)
      (V' := ⟨j ''ᵁ V', (show IsAffineOpen V' from hV'aff).image_of_isOpenImmersion j⟩) hle1 hid
    have hrr : restrict hle1 (restrict hVP ((g.app U.1).hom a)) = restrict hle ((g.app U.1).hom a) := by
      simp only [restrict, ← CommRingCat.comp_apply]
      rw [Category.assoc, ← Functor.map_comp]
      rfl
    rw [hrr] at hid'
    have h2 := (idl ⟨V', hV'aff⟩ hle).mpr hid'
    have hmem := mem_opensRange_affineBlowupChart_of_ideal_eq_span (I.ideal U) h hnzd y ⟨a, ha⟩
      ⟨⟨V', hV'aff⟩, hyV', h2⟩
    rw [← Scheme.Hom.image_top_eq_opensRange] at hmem
    exact ⟨y, hmem, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨V', hV'aff, hyV', hV'le⟩ := (Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens Y)) hy
    have hle : j ''ᵁ V' ≤ g ⁻¹ᵁ U.1 := by
      rintro _ ⟨y', -, rfl⟩
      rw [← hrange]
      exact ⟨y', rfl⟩
    have h1 := comap_specIdealSheaf_ideal_eq_span (I.ideal U) h ⟨a, ha⟩ ⟨V', hV'aff⟩ hV'le
    exact ⟨⟨j ''ᵁ V', (show IsAffineOpen V' from hV'aff).image_of_isOpenImmersion j⟩, hle, ⟨y, hyV', rfl⟩,
      (idl ⟨V', hV'aff⟩ hle).mp h1⟩

theorem isAffineOpen_generatorLocus {W B : Scheme.{u}} (ν : W ⟶ B) (b : B ⟶ X) [IsFinite ν] (I : X.IdealSheafData)
    (hb : Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong b I) (hEC : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (I.comap (ν ≫ b)))
    {a : Γ(X, U.1)} (ha : a ∈ I.ideal U) :
    IsAffineOpen (generatorLocus (I.comap (ν ≫ b)) ((ν ≫ b) ⁻¹ᵁ U.1) ((ν ≫ b).app U.1).hom a) := by
  have : IsOpenImmersion U.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec U.2
  have hJ : I.comap U.2.fromSpec = specIdealSheaf (I.ideal U) := comap_fromSpec_eq_specIdealSheaf U I
  have hb' : IsBlowupAlongIdealSheaf b I := hb
  have hπ : IsBlowupAlongIdealSheaf (pullback.snd b U.2.fromSpec) (specIdealSheaf (I.ideal U)) := by
    have := hb'.pullback_snd_of_isOpenImmersion U.2.fromSpec
    rwa [hJ] at this
  have hπnzd := hπ.isLocallyGeneratedByNonZeroDivisor_comap
  obtain ⟨t, ht⟩ := exists_lift_toSpec_of_isLocallyGeneratedByNonZeroDivisor (I.ideal U)
    (pullback.snd b U.2.fromSpec) hπnzd
  obtain ⟨s, hs⟩ := hπ.exists_lift (AffineBlowup.toSpec (I.ideal U))
    (isLocallyGeneratedByNonZeroDivisor_comap_toSpec (I.ideal U))
  have hts : t ≫ s = 𝟙 _ := hπ.hom_ext hπnzd (by rw [Category.assoc, hs, ht]) (Category.id_comp _)
  have hst : s ≫ t = 𝟙 _ := by
    symm
    refine affineBlowup_hom_ext _ _ (by rw [Category.assoc, ht, hs, Category.id_comp]) ?_
    rw [Category.id_comp]
    exact isLocallyGeneratedByNonZeroDivisor_comap_toSpec (I.ideal U)
  have : IsIso t := ⟨⟨s, hts, hst⟩⟩
  have : MorphismProperty.IsStableUnderBaseChange @IsAffineHom := isAffineHom_isStableUnderBaseChange
  have : IsAffineHom (pullback.snd ν (pullback.fst b U.2.fromSpec)) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) (IsPullback.of_hasPullback ν _) inferInstance
  have hcomp : ((pullback.snd ν (pullback.fst b U.2.fromSpec) ≫ t) ≫ AffineBlowup.toSpec (I.ideal U)) ≫
      U.2.fromSpec = pullback.fst ν (pullback.fst b U.2.fromSpec) ≫ ν ≫ b := by
    simp only [Category.assoc]
    rw [reassoc_of% ht, ← pullback.condition, ← pullback.condition_assoc]
  have hrange : (pullback.fst ν (pullback.fst b U.2.fromSpec)).opensRange = (ν ≫ b) ⁻¹ᵁ U.1 := by
    have hoR := IsAffineOpen.opensRange_fromSpec (X := X) (U := U.1) U.2
    rw [Scheme.Hom.opensRange_pullbackFst, Scheme.Hom.opensRange_pullbackFst, hoR]
    rfl
  exact isAffineOpen_generatorLocus_of_lift U (ν ≫ b) I _ _ hcomp hrange hEC ha

end Desingularization.FunctorialResolution.CartierPullback
