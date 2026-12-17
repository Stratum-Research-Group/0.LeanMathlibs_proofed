import Foliation.AllRanks.Global.Assembly.KummerChartLayerStatements
import Foliation.Curves.GaloisCharts.ResolutionLocalRingsProperties
import Foliation.AllRanks.Global.PrincipalizationRule.EffectiveCartierPullback

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Assembly

section
variable {F E : Type*} [Field F] [Field E] (e : F →+* E)

theorem isNonunitIn_ringHom_image_iff (A : Set F) (z : F) : IsNonunitIn (e '' A) (e z) ↔ IsNonunitIn A z := by
  unfold IsNonunitIn
  rw [map_eq_zero_iff e e.injective, ← map_inv₀, e.injective.mem_set_image]

theorem isNonunitIn_ringHom_apply_iff_preimage (B : Set E) (z : F) : IsNonunitIn B (e z) ↔ IsNonunitIn (e ⁻¹' B) z := by
  unfold IsNonunitIn
  rw [map_eq_zero_iff e e.injective, ← map_inv₀]
  exact Iff.rfl

theorem ringDominates_ringHom_image_iff (A : Set F) (B : Set E) :
    RingDominates (e '' A) B ↔ RingDominates A (e ⁻¹' B) := by
  unfold RingDominates
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun z hz => h1 ⟨z, hz, rfl⟩, fun z hz => ?_⟩
    rw [← isNonunitIn_ringHom_image_iff e A z, h2 _ ⟨z, hz, rfl⟩, isNonunitIn_ringHom_apply_iff_preimage]
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact h1 hz
    · rintro _ ⟨z, hz, rfl⟩
      rw [isNonunitIn_ringHom_image_iff, h2 z hz, isNonunitIn_ringHom_apply_iff_preimage]

end

section
variable (R : Hironaka.ResolutionRule.{u}) (k : Type u) [Field k] [CharZero k]
  {E : Type u} [Field E] [Algebra k E] (D : Subalgebra k E) (hD : D.FG) (f : D)

noncomputable def principalIdealSheaf : (Spec (.of D)).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (Ideal.span {(Scheme.ΓSpecIso (.of D)).inv f})

theorem specGammaIso_injective : Function.Injective (Scheme.ΓSpecIso (.of D)).hom.hom := fun a b h => by
  simpa using congrArg (Scheme.ΓSpecIso (.of D)).inv.hom h

instance isDomain_specGamma : IsDomain Γ(Spec (.of D), ⊤) :=
  Function.Injective.isDomain (Scheme.ΓSpecIso (.of D)).hom.hom (specGammaIso_injective k D)

theorem specGammaIso_inv_ne_zero (hf : f ≠ 0) : (Scheme.ΓSpecIso (.of D)).inv f ≠ 0 := by
  intro h
  apply hf
  have := congrArg (Scheme.ΓSpecIso (.of D)).hom.hom h
  simpa using this

theorem principalIdealSheaf_isEffectiveCartier (hf : f ≠ 0) : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (principalIdealSheaf k D f) := by
  intro x
  refine ⟨⟨⊤, isAffineOpen_top _⟩, (Scheme.ΓSpecIso (.of D)).inv f, trivial,
    mem_nonZeroDivisors_of_ne_zero (specGammaIso_inv_ne_zero k D f hf), Scheme.IdealSheafData.ofIdealTop_ideal_top _⟩

theorem genericPoint_not_mem_principalIdealSheaf_support (hf : f ≠ 0) : genericPoint (Spec (.of D)) ∉ (principalIdealSheaf k D f).support := by
  intro h
  rw [Scheme.IdealSheafData.mem_support_iff] at h
  have h1 := h ⟨⊤, isAffineOpen_top _⟩
  rw [principalIdealSheaf, Scheme.IdealSheafData.ofIdealTop_ideal_top] at h1
  have hne : ((Spec (.of D)).basicOpen ((Scheme.ΓSpecIso (.of D)).inv f) : Set (Spec (.of D))).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h0
    apply specGammaIso_inv_ne_zero k D f hf
    rw [← AlgebraicGeometry.basicOpen_eq_bot_iff]
    exact TopologicalSpace.Opens.ext h0
  have hg : genericPoint (Spec (.of D)) ∈ (Spec (.of D)).basicOpen ((Scheme.ΓSpecIso (.of D)).inv f) := by
    show genericPoint (Spec (.of D)) ∈ ((Spec (.of D)).basicOpen ((Scheme.ΓSpecIso (.of D)).inv f) : Set _)
    rw [(genericPoint_spec (Spec (.of D))).mem_open_set_iff (Scheme.basicOpen _ _).isOpen]
    obtain ⟨y, hy⟩ := hne
    exact ⟨y, trivial, hy⟩
  rw [Scheme.mem_zeroLocus_iff] at h1
  exact h1 _ (Ideal.subset_span rfl) hg

noncomputable def specFunctionFieldEmbedding : (Spec (.of D)).functionField →+* E :=
  haveI : Nonempty (⊤ : (Spec (.of D)).Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  haveI := functionField_isFractionRing_of_isAffineOpen (Spec (.of D)) ⊤ (isAffineOpen_top _)
  IsFractionRing.lift (A := Γ(Spec (.of D), ⊤))
    (g := (algebraMap D E).comp (Scheme.ΓSpecIso (.of D)).hom.hom)
    (fun _ _ h => specGammaIso_injective k D (Subtype.val_injective h))

theorem specFunctionFieldEmbedding_germ (d : D) :
    haveI : Nonempty (⊤ : (Spec (.of D)).Opens) := ⟨⟨genericPoint _, trivial⟩⟩
    specFunctionFieldEmbedding k D ((Spec (.of D)).germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of D)).inv d)) = (d : E) := by
  haveI : Nonempty (⊤ : (Spec (.of D)).Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  haveI := functionField_isFractionRing_of_isAffineOpen (Spec (.of D)) ⊤ (isAffineOpen_top _)
  have := IsFractionRing.lift_algebraMap (A := Γ(Spec (.of D), ⊤)) (K := (Spec (.of D)).functionField)
    (g := (algebraMap D E).comp (Scheme.ΓSpecIso (.of D)).hom.hom)
    (fun _ _ h => specGammaIso_injective k D (Subtype.val_injective h)) ((Scheme.ΓSpecIso (.of D)).inv d)
  refine this.trans ?_
  simp

theorem specFunctionFieldEmbedding_algebraMap (a : Γ(Spec (.of D), ⊤)) :
    haveI : Nonempty (⊤ : (Spec (.of D)).Opens) := ⟨⟨genericPoint _, trivial⟩⟩
    specFunctionFieldEmbedding k D (algebraMap Γ(Spec (.of D), ⊤) (Spec (.of D)).functionField a) =
                              ((Scheme.ΓSpecIso (.of D)).hom a : E) := by
  haveI : Nonempty (⊤ : (Spec (.of D)).Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  haveI := functionField_isFractionRing_of_isAffineOpen (Spec (.of D)) ⊤ (isAffineOpen_top _)
  exact IsFractionRing.lift_algebraMap (A := Γ(Spec (.of D), ⊤)) (K := (Spec (.of D)).functionField)
    (g := (algebraMap D E).comp (Scheme.ΓSpecIso (.of D)).hom.hom)
    (fun _ _ h => specGammaIso_injective k D (Subtype.val_injective h)) a

theorem specFunctionFieldEmbedding_exists_div (z : (Spec (.of D)).functionField) : ∃ a ∈ D, ∃ b ∈ D, b ≠ 0 ∧ specFunctionFieldEmbedding k D z = a / b := by
  haveI : Nonempty (⊤ : (Spec (.of D)).Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  haveI := functionField_isFractionRing_of_isAffineOpen (Spec (.of D)) ⊤ (isAffineOpen_top _)
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Γ(Spec (.of D), ⊤)) z
  refine ⟨_, ((Scheme.ΓSpecIso (.of D)).hom a).2, _, ((Scheme.ΓSpecIso (.of D)).hom b).2, ?_, ?_⟩
  · intro h0
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    apply hb0
    apply specGammaIso_injective k D
    rw [map_zero]
    exact Subtype.val_injective h0
  · rw [map_div₀, specFunctionFieldEmbedding_algebraMap, specFunctionFieldEmbedding_algebraMap]

noncomputable abbrev specResolutionSeq : Hironaka.BlowupSeq (Spec (.of D)) := Curves.GaloisCharts.ruleResolutionSeq R k D hD

end

section
variable (R : Hironaka.ResolutionRule.{u}) (hR : Hironaka.IsResolutionRule R) (k : Type u) [Field k] [CharZero k]
  {E : Type u} [Field E] [Algebra k E] (D : Subalgebra k E) (hD : D.FG) (f : D)
include hR

theorem specResolutionSeq_smooth : Smooth ((specResolutionSeq R k D hD).topMap ≫ Curves.GaloisCharts.specStructureMap k D) := by
  haveI := Curves.GaloisCharts.locallyOfFiniteType_specStructureMap k D hD
  exact (Curves.GaloisCharts.ruleResolutionSeq_isResolution R k D hD hR).1

theorem specResolutionSeq_isProper : IsProper (specResolutionSeq R k D hD).topMap := by
  haveI := Curves.GaloisCharts.locallyOfFiniteType_specStructureMap k D hD
  exact (Curves.GaloisCharts.ruleResolutionSeq_isResolution R k D hD hR).2.1

theorem specResolutionSeq_isIso_of_isLocallyGeneratedByNonZeroDivisor_over_smoothLocus : haveI := Curves.GaloisCharts.locallyOfFiniteType_specStructureMap k D hD
    IsIso ((specResolutionSeq R k D hD).topMap ∣_ (Curves.GaloisCharts.specStructureMap k D).smoothLocus) := by
  haveI := Curves.GaloisCharts.locallyOfFiniteType_specStructureMap k D hD
  exact (Curves.GaloisCharts.ruleResolutionSeq_isResolution R k D hD hR).2.2.1

theorem specResolutionSeq_isIntegral : AlgebraicGeometry.IsIntegral (specResolutionSeq R k D hD).top := Curves.GaloisCharts.ruleResolutionSeq_isIntegral_top R k D hD hR

variable [AlgebraicGeometry.IsIntegral (specResolutionSeq R k D hD).top]

theorem specResolutionSeq_genericPoint : (specResolutionSeq R k D hD).topMap (genericPoint (specResolutionSeq R k D hD).top) = genericPoint (Spec (.of D)) := by
  haveI := Curves.GaloisCharts.locallyOfFiniteType_specStructureMap k D hD
  exact Curves.GaloisCharts.map_genericPoint_of_isIso_restrict _ _ (Curves.GaloisCharts.ruleResolutionSeq_smoothLocus_nonempty k D hD) (specResolutionSeq_isIso_of_isLocallyGeneratedByNonZeroDivisor_over_smoothLocus R hR k D hD)

theorem genericPoint_not_mem_specResolutionSeq_principalIdealSheaf_support (hf : f ≠ 0) :
    genericPoint (specResolutionSeq R k D hD).top ∉ ((principalIdealSheaf k D f).comap (specResolutionSeq R k D hD).topMap).support := by
  rw [Scheme.IdealSheafData.support_comap]
  show (specResolutionSeq R k D hD).topMap (genericPoint (specResolutionSeq R k D hD).top) ∉ (principalIdealSheaf k D f).support
  rw [specResolutionSeq_genericPoint R hR k D hD]
  exact genericPoint_not_mem_principalIdealSheaf_support k D f hf

theorem specResolutionSeq_principalIdealSheaf_isEffectiveCartier (hf : f ≠ 0) : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((principalIdealSheaf k D f).comap (specResolutionSeq R k D hD).topMap) := by
  haveI : AlgebraicGeometry.IsReduced (specResolutionSeq R k D hD).top := Hironaka.isReduced_of_smooth' _ (specResolutionSeq_smooth R hR k D hD)
  refine PrincipalizationRule.isEffectiveCartier_comap_of_dense _ _ (principalIdealSheaf_isEffectiveCartier k D f hf) ?_
  refine IsOpen.dense ((principalIdealSheaf k D f).support.isClosed.isOpen_compl.preimage (specResolutionSeq R k D hD).topMap.continuous) ?_
  refine ⟨genericPoint _, ?_⟩
  show (specResolutionSeq R k D hD).topMap (genericPoint (specResolutionSeq R k D hD).top) ∉ (principalIdealSheaf k D f).support
  rw [specResolutionSeq_genericPoint R hR k D hD]
  exact genericPoint_not_mem_principalIdealSheaf_support k D f hf

theorem specResolutionSeq_principalIdealSheaf_support_compl_nonempty (hf : f ≠ 0) : (((principalIdealSheaf k D f).comap (specResolutionSeq R k D hD).topMap).support.compl : Set (specResolutionSeq R k D hD).top).Nonempty :=
  ⟨_, genericPoint_not_mem_specResolutionSeq_principalIdealSheaf_support R hR k D hD f hf⟩

end

section
variable (R : Hironaka.ResolutionRule.{u}) (hR : Hironaka.IsResolutionRule R) (P : PrincipalizationRule.{u})
  (k : Type u) [Field k] [CharZero k] {E : Type u} [Field E] [Algebra k E] (D : Subalgebra k E) (hD : D.FG) (f : D)
  (hf : f ≠ 0) [AlgebraicGeometry.IsIntegral (specResolutionSeq R k D hD).top]
include hR hf

noncomputable def principalizationOfResolvedSpec : BlowupSeqWithDivisors ((specResolutionSeq R k D hD).topMap ≫ Curves.GaloisCharts.specStructureMap k D) :=
  haveI := Curves.GaloisCharts.locallyOfFiniteType_specStructureMap k D hD
  haveI := specResolutionSeq_smooth R hR k D hD
  haveI := specResolutionSeq_isProper R hR k D hD
  P k (specResolutionSeq R k D hD).top ((specResolutionSeq R k D hD).topMap ≫ Curves.GaloisCharts.specStructureMap k D) _ (specResolutionSeq_principalIdealSheaf_isEffectiveCartier R hR k D hD f hf)

variable (hP : IsGoodPrincipalizationRule P)
include hP

theorem principalizationOfResolvedSpec_good : (principalizationOfResolvedSpec R hR P k D hD f hf).IsPrincipalization ((principalIdealSheaf k D f).comap (specResolutionSeq R k D hD).topMap) := by
  haveI := Curves.GaloisCharts.locallyOfFiniteType_specStructureMap k D hD
  haveI := specResolutionSeq_smooth R hR k D hD
  haveI := specResolutionSeq_isProper R hR k D hD
  exact hP.isPrincipalization k _ _ _ (specResolutionSeq_principalIdealSheaf_isEffectiveCartier R hR k D hD f hf)

theorem principalizationOfResolvedSpec_isIntegral : AlgebraicGeometry.IsIntegral (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top := by
  have hG := principalizationOfResolvedSpec_good R hR P k D hD f hf hP
  haveI : AlgebraicGeometry.IsReduced (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top := Hironaka.isReduced_of_smooth' _ hG.smooth
  exact Curves.GaloisCharts.isIntegral_of_isIso_restrict_of_dense _ _ hG.isIso_restrict_compl_support (specResolutionSeq_principalIdealSheaf_support_compl_nonempty R hR k D hD f hf) hG.dense_preimage_compl_support

variable [AlgebraicGeometry.IsIntegral (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top]

noncomputable def resolvedSpecFunctionFieldEquiv : (specResolutionSeq R k D hD).top.functionField ≃+* (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.functionField :=
  (Curves.GaloisCharts.exists_functionFieldEquiv_germ_of_isIso_restrict (principalizationOfResolvedSpec R hR P k D hD f hf).seq.topMap _ (specResolutionSeq_principalIdealSheaf_support_compl_nonempty R hR k D hD f hf)
    (principalizationOfResolvedSpec_good R hR P k D hD f hf hP).isIso_restrict_compl_support).choose

theorem resolvedSpecFunctionFieldEquiv_germ (s : Γ((specResolutionSeq R k D hD).top, ⊤)) :
    haveI : Nonempty (⊤ : (specResolutionSeq R k D hD).top.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
    haveI : Nonempty (⊤ : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
    resolvedSpecFunctionFieldEquiv R hR P k D hD f hf hP ((specResolutionSeq R k D hD).top.germToFunctionField ⊤ s) =
      (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.germToFunctionField ⊤ ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.topMap.appTop s) := by
  haveI : Nonempty (⊤ : (specResolutionSeq R k D hD).top.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  haveI : Nonempty ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.topMap ⁻¹ᵁ (⊤ : (specResolutionSeq R k D hD).top.Opens)) :=
    ⟨⟨genericPoint _, trivial⟩⟩
  exact (Curves.GaloisCharts.exists_functionFieldEquiv_germ_of_isIso_restrict (principalizationOfResolvedSpec R hR P k D hD f hf).seq.topMap _ (specResolutionSeq_principalIdealSheaf_support_compl_nonempty R hR k D hD f hf)
    (principalizationOfResolvedSpec_good R hR P k D hD f hf hP).isIso_restrict_compl_support).choose_spec ⊤ s

noncomputable def principalizedSpecFunctionFieldEmbedding : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.functionField →+* E :=
  (specFunctionFieldEmbedding k D).comp ((Curves.GaloisCharts.functionFieldSpecEquivTop R hR k D hD).symm.toRingHom.comp (resolvedSpecFunctionFieldEquiv R hR P k D hD f hf hP).symm.toRingHom)

theorem principalizedSpecFunctionFieldEmbedding_germ (d : D) :
    haveI : Nonempty (⊤ : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
    principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.germToFunctionField ⊤
                                           (((principalizationOfResolvedSpec R hR P k D hD f hf).seq.topMap ≫ (specResolutionSeq R k D hD).topMap).appTop ((Scheme.ΓSpecIso (.of D)).inv d)))
                                           = (d : E) := by
  haveI : Nonempty (⊤ : (Spec (.of D)).Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  haveI : Nonempty (⊤ : (specResolutionSeq R k D hD).top.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  haveI : Nonempty (⊤ : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  have h1 := resolvedSpecFunctionFieldEquiv_germ R hR P k D hD f hf hP ((specResolutionSeq R k D hD).topMap.appTop ((Scheme.ΓSpecIso (.of D)).inv d))
  have h2 := Curves.GaloisCharts.functionFieldSpecEquivTop_germ R hR k D hD ((Scheme.ΓSpecIso (.of D)).inv d)
  have e3 : ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.topMap ≫ (specResolutionSeq R k D hD).topMap).appTop ((Scheme.ΓSpecIso (.of D)).inv d)
      = (principalizationOfResolvedSpec R hR P k D hD f hf).seq.topMap.appTop ((specResolutionSeq R k D hD).topMap.appTop ((Scheme.ΓSpecIso (.of D)).inv d)) :=
    rfl
  rw [e3, ← h1]
  simp only [principalizedSpecFunctionFieldEmbedding, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.symm_apply_apply]
  rw [← h2, RingEquiv.symm_apply_apply]
  exact specFunctionFieldEmbedding_germ k D d

theorem principalizedSpecFunctionFieldEmbedding_unique (e' : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.functionField →+* E)
    (he' : haveI : Nonempty (⊤ : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
      ∀ d : D, e' ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.germToFunctionField ⊤
      (((principalizationOfResolvedSpec R hR P k D hD f hf).seq.topMap ≫ (specResolutionSeq R k D hD).topMap).appTop ((Scheme.ΓSpecIso (.of D)).inv d)))
      = (d : E)) :
    e' = principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP := by
  haveI : Nonempty (⊤ : (Spec (.of D)).Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  haveI : Nonempty (⊤ : (specResolutionSeq R k D hD).top.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  haveI : Nonempty (⊤ : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  haveI := functionField_isFractionRing_of_isAffineOpen (Spec (.of D)) ⊤ (isAffineOpen_top _)
  set c : (Spec (.of D)).functionField ≃+* (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.functionField :=
    (Curves.GaloisCharts.functionFieldSpecEquivTop R hR k D hD).trans (resolvedSpecFunctionFieldEquiv R hR P k D hD f hf hP) with hc
  have hcg : ∀ s : Γ(Spec (.of D), ⊤), c ((Spec (.of D)).germToFunctionField ⊤ s) =
      (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.germToFunctionField ⊤
        (((principalizationOfResolvedSpec R hR P k D hD f hf).seq.topMap ≫ (specResolutionSeq R k D hD).topMap).appTop s) := by
    intro s
    rw [hc, RingEquiv.trans_apply, Curves.GaloisCharts.functionFieldSpecEquivTop_germ, resolvedSpecFunctionFieldEquiv_germ]
    rfl
  have h : e'.comp c.toRingHom = (principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP).comp c.toRingHom := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors Γ(Spec (.of D), ⊤))
    ext s
    obtain ⟨d, rfl⟩ : ∃ d, (Scheme.ΓSpecIso (.of D)).inv d = s :=
      ⟨(Scheme.ΓSpecIso (.of D)).hom s, by simp⟩
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    change e' (c ((Spec (.of D)).germToFunctionField ⊤ _)) =
      principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP (c ((Spec (.of D)).germToFunctionField ⊤ _))
    rw [hcg, he', principalizedSpecFunctionFieldEmbedding_germ]
  ext x
  have := congrArg (fun g => g (c.symm x)) h
  simpa using this

theorem principalizedSpecFunctionFieldEmbedding_exists_div (z : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.functionField) :
    ∃ a ∈ D, ∃ b ∈ D, b ≠ 0 ∧ principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP z = a / b :=
  specFunctionFieldEmbedding_exists_div k D _

end

end Foliation.AllRanks.Global.Assembly
