import Desingularization.KummerCovers.ToricChart

open AlgebraicGeometry CategoryTheory Limits TensorProduct

universe u
namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.NormalizationGluing

theorem le_preimage_top {X Y : Scheme.{u}} (f : X ⟶ Y) (V : X.Opens) : V ≤ f ⁻¹ᵁ ⊤ := fun _ _ => trivial

theorem SectionsAlgebraMapEqAppLE {R : Type u} [CommRing R] {V : Scheme.{u}} (g : V ⟶ Spec (CommRingCat.of R)) (U : V.Opens) :
    CommRingCat.ofHom (sectionOver g U) = (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ g.appLE ⊤ U (le_preimage_top _ _) := by
  rfl

theorem exists_tensor_iso {O O' : Type u} [CommRing O] [CommRing O'] [Algebra O O'] {W : Scheme.{u}}
    (g : W ⟶ Spec (CommRingCat.of O)) (U : W.Opens) (hU : IsAffineOpen U) :
    letI := (sectionOver g U).toAlgebra
    ∃ α : CommRingCat.of (Γ(W, U) ⊗[O] O') ≅
        Γ(pullback g (Spec.map (CommRingCat.ofHom (algebraMap O O'))),
          pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap O O'))) ⁻¹ᵁ U),
      CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom ≫ α.hom =
        (Scheme.ΓSpecIso (CommRingCat.of O')).inv ≫
          (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap O O')))).appLE ⊤ _ (le_preimage_top _ _) := by
  let := (sectionOver g U).toAlgebra
  set h := Spec.map (CommRingCat.ofHom (algebraMap O O'))
  have H := IsPullback.of_hasPullback g h
  have hUY : pullback.fst g h ⁻¹ᵁ U = pullback.fst g h ⁻¹ᵁ U ⊓ pullback.snd g h ⁻¹ᵁ ⊤ := by simp
  have P := (isIso_pushoutSection_iff H (US := ⊤) (UT := ⊤) (UX := U) le_top le_top hUY).mp
    (isIso_pushoutSection_of_isAffineOpen H le_top le_top hUY (isAffineOpen_top _) (isAffineOpen_top _) hU)
  have P' := P.of_iso (Scheme.ΓSpecIso (CommRingCat.of O)) (Iso.refl _) (Scheme.ΓSpecIso (CommRingCat.of O'))
    (Iso.refl _) (f' := CommRingCat.ofHom (algebraMap O Γ(W, U)))
    (inl' := (pullback.fst g h).appLE U _ (by simp))
    (g' := CommRingCat.ofHom (algebraMap O O'))
    (inr' := (Scheme.ΓSpecIso (CommRingCat.of O')).inv ≫ (pullback.snd g h).appLE ⊤ _ (le_preimage_top _ _))
    (by rw [RingHom.algebraMap_toAlgebra, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.NormalizationGluing.SectionsAlgebraMapEqAppLE]; simp)
    (by
      have := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap O O'))
      rw [← this]
      simp only [h, Scheme.Hom.appLE]
      congr 1)
    (by simp) (by simp)
  exact ⟨(CommRingCat.isPushout_tensorProduct O Γ(W, U) O').isoIsPushout _ _ P',
    IsPushout.inr_isoIsPushout_hom _ _ _ _⟩

theorem exists_away_iso {O' : Type u} [CommRing O'] {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of O'))
    (ϖ' : O') (U : Y.Opens) (hU : IsAffineOpen U) {A L : Type u} [CommRing A] [CommRing L] [Algebra A L]
    (ι : O' →+* A) [IsLocalization.Away (ι ϖ') L]
    (α : CommRingCat.of A ≅ Γ(Y, U))
    (hα : CommRingCat.ofHom ι ≫ α.hom = (Scheme.ΓSpecIso (CommRingCat.of O')).inv ≫ p.appLE ⊤ U (le_preimage_top _ _)) :
    ∃ β : CommRingCat.of L ≅ Γ(pullback p (Spec.map (CommRingCat.ofHom (algebraMap O' (Localization.Away ϖ')))),
        awayPullbackFst p ϖ' ⁻¹ᵁ U),
      CommRingCat.ofHom (algebraMap A L) ≫ β.hom = α.hom ≫ (awayPullbackFst p ϖ').appLE U _ le_rfl := by
  set j := Spec.map (CommRingCat.ofHom (algebraMap O' (Localization.Away ϖ')))
  have H := IsPullback.of_hasPullback p j
  have hUY : pullback.fst p j ⁻¹ᵁ U = pullback.fst p j ⁻¹ᵁ U ⊓ pullback.snd p j ⁻¹ᵁ ⊤ := by simp
  have P := (isIso_pushoutSection_iff H (US := ⊤) (UT := ⊤) (UX := U) le_top le_top hUY).mp
    (isIso_pushoutSection_of_isAffineOpen H le_top le_top hUY (isAffineOpen_top _) (isAffineOpen_top _) hU)
  have P' := P.of_iso (Scheme.ΓSpecIso (CommRingCat.of O')) α.symm
    (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away ϖ'))) (Iso.refl _)
    (f' := CommRingCat.ofHom ι)
    (g' := CommRingCat.ofHom (algebraMap O' (Localization.Away ϖ')))
    (inl' := α.hom ≫ (pullback.fst p j).appLE U _ le_rfl)
    (inr' := (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away ϖ'))).inv ≫
      (pullback.snd p j).appLE ⊤ _ (le_preimage_top _ _))
    (by
      rw [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, hα, Iso.hom_inv_id_assoc])
    (by
      have := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap O' (Localization.Away ϖ')))
      rw [← this]
      simp only [j, Scheme.Hom.appLE]
      congr 1)
    (by simp) (by simp)
  have Q := CommRingCat.isPushout_of_isLocalization (R := O') (S := A) (Rₘ := Localization.Away ϖ') (Sₘ := L) ι
    (IsLocalization.Away.map _ _ ι ϖ') (IsLocalization.map_comp _) (Submonoid.powers ϖ')
  exact ⟨Q.isoIsPushout _ _ P', IsPushout.inl_isoIsPushout_hom _ _ _ _⟩

theorem exists_integralClosure_equiv {A B A'' B'' C : Type u} [CommRing A] [CommRing B] [CommRing A'']
    [CommRing B''] [CommRing C] [Algebra A B] [Algebra A'' B''] [Algebra A C] [Algebra C B]
    [IsScalarTower A C B] [IsIntegralClosure C A B] (α : A ≃+* A'') (β : B ≃+* B'')
    (hc : (algebraMap A'' B'').comp α.toRingHom = β.toRingHom.comp (algebraMap A B)) :
    ∃ γ : C ≃+* integralClosure A'' B'', ∀ a, γ (algebraMap A C a) = algebraMap A'' _ (α a) := by
  have hc' : (algebraMap A B).comp α.symm.toRingHom = β.symm.toRingHom.comp (algebraMap A'' B'') := by
    ext x
    have := congr($hc (α.symm x))
    simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply] at this ⊢
    rw [this, RingEquiv.symm_apply_apply]
  have hmem : ∀ c : C, β (algebraMap C B c) ∈ integralClosure A'' B'' := fun c =>
    IsIntegral.map_of_comp_eq α.toRingHom β.toRingHom hc
      ((IsIntegralClosure.isIntegral_iff (A := C)).mpr ⟨c, rfl⟩)
  let f : C →+* integralClosure A'' B'' :=
    (β.toRingHom.comp (algebraMap C B)).codRestrict (integralClosure A'' B'').toSubring hmem
  have hf : Function.Bijective f := by
    refine ⟨fun x y hxy => IsIntegralClosure.algebraMap_injective C A B (β.injective (congrArg Subtype.val hxy)),
      fun ⟨t, ht⟩ => ?_⟩
    have hi : IsIntegral A (β.symm t) :=
      IsIntegral.map_of_comp_eq α.symm.toRingHom β.symm.toRingHom hc' ht
    obtain ⟨y, hy⟩ := (IsIntegralClosure.isIntegral_iff (A := C)).mp hi
    exact ⟨y, Subtype.ext (by simp [f, hy])⟩
  refine ⟨RingEquiv.ofBijective f hf, fun a => Subtype.ext ?_⟩
  have := congr($hc a)
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at this
  simp [f, ← IsScalarTower.algebraMap_apply, this]

theorem normalizationLocallyIntegralClosure : NormalizationLocallyIntegralClosure.{u} := by
  intro O _ _ _ X W f π O' _ _ _ _ ϖ' U C _ _ _ _ hfin hic
  set h := Spec.map (CommRingCat.ofHom (algebraMap O O'))
  set p := pullback.snd (π ≫ f) h
  set η := awayPullbackFst p ϖ'
  set U' := pullback.fst (π ≫ f) h ⁻¹ᵁ U.1
  have : IsAffineHom (pullback.fst (π ≫ f) h) := isAffineHom_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback (π ≫ f) h).flip inferInstance
  letI := (sectionOver (π ≫ f) U.1).toAlgebra
  have hU' : IsAffineOpen U' := U.2.preimage _
  obtain ⟨α, hα⟩ := exists_tensor_iso (O' := O') (π ≫ f) U.1 U.2
  let ι : O' →+* Γ(W, U.1) ⊗[O] O' := Algebra.TensorProduct.includeRight.toRingHom
  have : IsLocalization.Away (ι ϖ') (Localization.Away ((1 : Γ(W, U.1)) ⊗ₜ[O] ϖ')) :=
    inferInstanceAs (IsLocalization.Away ((1 : Γ(W, U.1)) ⊗ₜ[O] ϖ') _)
  obtain ⟨β, hβ⟩ := exists_away_iso (L := Localization.Away ((1 : Γ(W, U.1)) ⊗ₜ[O] ϖ')) p ϖ' U' hU' ι α hα
  letI := (η.app U').hom.toAlgebra
  have hc : (algebraMap Γ(pullback (π ≫ f) h, U') Γ(pullback p (Spec.map (CommRingCat.ofHom (algebraMap O' (Localization.Away ϖ')))), η ⁻¹ᵁ U')).comp
      α.commRingCatIsoToRingEquiv.toRingHom =
      β.commRingCatIsoToRingEquiv.toRingHom.comp
        (algebraMap (Γ(W, U.1) ⊗[O] O') (Localization.Away ((1 : Γ(W, U.1)) ⊗ₜ[O] ϖ'))) := by
    refine RingHom.ext fun x => ?_
    have := congr($hβ x)
    simp only [RingHom.algebraMap_toAlgebra, Scheme.Hom.app_eq_appLE]
    exact this.symm
  obtain ⟨γ, hγ⟩ := exists_integralClosure_equiv (C := C) (A := Γ(W, U.1) ⊗[O] O')
    (B := Localization.Away ((1 : Γ(W, U.1)) ⊗ₜ[O] ϖ')) α.commRingCatIsoToRingEquiv β.commRingCatIsoToRingEquiv hc
  have hVo : IsAffineOpen (η.fromNormalization ⁻¹ᵁ U') := hU'.preimage _
  let oi := η.normalizationObjIso hU'
  let ψi : CommRingCat.of C ≅ Γ(η.normalization, η.fromNormalization ⁻¹ᵁ U') := γ.toCommRingCatIso ≪≫ oi.symm
  let e : (η.fromNormalization ⁻¹ᵁ U' : Scheme.{u}) ≅ Spec (CommRingCat.of C) :=
    hVo.isoSpec ≪≫ Scheme.Spec.mapIso ψi.op
  let j : (U' : Scheme.{u}) ≅ Spec (CommRingCat.of (Γ(W, U.1) ⊗[O] O')) := hU'.isoSpec ≪≫ Scheme.Spec.mapIso α.op
  have key1 : CommRingCat.ofHom (algebraMap (Γ(W, U.1) ⊗[O] O') C) ≫ ψi.hom = α.hom ≫ η.fromNormalization.app U' := by
    rw [Scheme.Hom.fromNormalization_app η hU']
    simp only [ψi, Iso.trans_hom, Iso.symm_hom, oi, ← Category.assoc]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun a => hγ a)
  have key2 : e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (Γ(W, U.1) ⊗[O] O') C)) =
      η.fromNormalization ∣_ U' ≫ j.hom := by
    simp only [e, j, Iso.trans_hom, IsAffineOpen.isoSpec_hom, Functor.mapIso_hom, Scheme.Spec_map, Iso.op_hom,
      Quiver.Hom.unop_op, Category.assoc]
    rw [← Spec.map_comp, key1, Spec.map_comp, ← Category.assoc, Scheme.Opens.toSpecΓ_naturality, Category.assoc]
  have key3 : j.hom ≫ Spec.map (CommRingCat.ofHom ι) = U'.ι ≫ p := by
    simp only [j, Iso.trans_hom, IsAffineOpen.isoSpec_hom, Functor.mapIso_hom, Scheme.Spec_map, Iso.op_hom,
      Quiver.Hom.unop_op, Category.assoc, U', p, h]
    rw [← Spec.map_comp, hα, Spec.map_comp, ← Category.assoc, Scheme.Opens.toSpecΓ_SpecMap_appLE, Category.assoc,
      Scheme.Opens.toSpecΓ_top, Category.assoc, ← Scheme.isoSpec_hom, Scheme.isoSpec_Spec_hom, ← Spec.map_comp,
      Iso.inv_hom_id, Spec.map_id, Category.comp_id, Scheme.Hom.resLE_comp_ι]
  refine ⟨η.fromNormalization ⁻¹ᵁ U', e, fun v => Iff.rfl, ?_, ?_⟩
  · have hs : e.hom ≫ Spec.map (CommRingCat.ofHom ((algebraMap (Γ(W, U.1) ⊗[O] O') C).comp ι)) =
        e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (Γ(W, U.1) ⊗[O] O') C)) ≫ Spec.map (CommRingCat.ofHom ι) := by
      rw [← Spec.map_comp]; rfl
    rw [hs, ← Category.assoc, key2, Category.assoc, key3, ← Category.assoc, morphismRestrict_ι, Category.assoc]
  · have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap (Γ(W, U.1) ⊗[O] O') C))) :=
      (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr hfin)
    have key2' : η.fromNormalization ∣_ U' =
        (e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (Γ(W, U.1) ⊗[O] O') C))) ≫ j.inv := by
      rw [key2, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    show IsFinite (η.fromNormalization ∣_ U')
    rw [key2']
    infer_instance

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.NormalizationGluing
