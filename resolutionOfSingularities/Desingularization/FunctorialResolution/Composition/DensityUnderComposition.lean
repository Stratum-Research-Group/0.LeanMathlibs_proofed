import Desingularization.FunctorialResolution.Composition.EffectiveCartierUnderComposition
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.SingleBlowup.BlowupResolutions

universe u

namespace Desingularization.FunctorialResolution.Composition

section

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) [IsIso (f ∣_ U)]

private theorem isOpenImmersion_ι_comp_of_isIso_restrict :
    IsOpenImmersion ((f ⁻¹ᵁ U).ι ≫ f) := by
  rw [← morphismRestrict_ι]
  infer_instance

theorem isOpen_image_of_isIso_restrict {P : Set X} (hP : IsOpen P) (hPU : P ⊆ (f ⁻¹ᵁ U : Set X)) :
    IsOpen (f '' P) := by
  have := isOpenImmersion_ι_comp_of_isIso_restrict f U
  have himg : f '' P = ((f ⁻¹ᵁ U).ι ≫ f) '' ((f ⁻¹ᵁ U).ι ⁻¹' P) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, rfl⟩ : x ∈ Set.range (f ⁻¹ᵁ U).ι := by
        rw [Scheme.Opens.range_ι]
        exact hPU hx
      exact ⟨z, hx, Scheme.Hom.comp_apply _ _ _⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(f ⁻¹ᵁ U).ι x, hx, by simp⟩
  rw [himg]
  exact ((f ⁻¹ᵁ U).ι ≫ f).isOpenEmbedding.isOpenMap _ (hP.preimage (f ⁻¹ᵁ U).ι.continuous)

theorem preimage_image_of_isIso_restrict {P : Set X} (hPU : P ⊆ (f ⁻¹ᵁ U : Set X)) :
    f ⁻¹' (f '' P) = P := by
  have := isOpenImmersion_ι_comp_of_isIso_restrict f U
  refine subset_antisymm ?_ (Set.subset_preimage_image _ _)
  rintro x ⟨p, hp, hpx⟩
  have hx : x ∈ (f ⁻¹ᵁ U : Set X) := by
    rw [SetLike.mem_coe, Scheme.Hom.mem_preimage, ← hpx]
    exact (Scheme.Hom.mem_preimage f).mp (hPU hp)
  obtain ⟨z, rfl⟩ : x ∈ Set.range (f ⁻¹ᵁ U).ι := by
    rw [Scheme.Opens.range_ι]
    exact hx
  obtain ⟨w, rfl⟩ : p ∈ Set.range (f ⁻¹ᵁ U).ι := by
    rw [Scheme.Opens.range_ι]
    exact hPU hp
  have hwz : w = z := ((f ⁻¹ᵁ U).ι ≫ f).isOpenEmbedding.injective (by
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact hpx)
  rw [← hwz]
  exact hp

theorem exists_preimage_of_isIso_restrict {y : Y} (hy : y ∈ U) : ∃ x : X, x ∈ f ⁻¹ᵁ U ∧ f x = y := by
  obtain ⟨x, hx⟩ := (f ∣_ U).surjective ⟨y, hy⟩
  refine ⟨x.1, x.2, ?_⟩
  have := congrArg Subtype.val hx
  rwa [morphismRestrict_base_coe] at this

theorem dense_preimage_of_isIso_restrict (hpre : Dense (f ⁻¹ᵁ U : Set X)) {O : Set Y} (hOd : Dense O) :
    Dense (f ⁻¹' O) := by
  rw [dense_iff_inter_open]
  intro V hV hne
  obtain ⟨x, hxV, hxU⟩ := dense_iff_inter_open.mp hpre V hV hne
  have hW : IsOpen (V ∩ (f ⁻¹ᵁ U : Set X)) := hV.inter (f ⁻¹ᵁ U).isOpen
  have himg := isOpen_image_of_isIso_restrict f U hW Set.inter_subset_right
  obtain ⟨y, ⟨p, hp, rfl⟩, hyO⟩ := dense_iff_inter_open.mp hOd _ himg ⟨f x, x, ⟨hxV, hxU⟩, rfl⟩
  exact ⟨p, hp.1, hyO⟩

theorem dense_image_of_isIso_restrict (hU : Dense (U : Set Y)) {O : Set X} (hOd : Dense O) :
    Dense (f '' O) := by
  rw [dense_iff_inter_open]
  intro V hV hne
  obtain ⟨y, hyV, hyU⟩ := dense_iff_inter_open.mp hU V hV hne
  obtain ⟨x, -, rfl⟩ := exists_preimage_of_isIso_restrict f U hyU
  have hW : IsOpen (f ⁻¹' (V ∩ (U : Set Y))) := (hV.inter U.isOpen).preimage f.continuous
  obtain ⟨z, hz, hzO⟩ := dense_iff_inter_open.mp hOd _ hW ⟨x, hyV, hyU⟩
  exact ⟨f z, hz.1, z, hzO, rfl⟩

theorem isIso_restrict_of_le {V : Y.Opens} (hVU : V ≤ U) : IsIso (f ∣_ V) := by
  have h1 : IsIso ((f ∣_ U) ∣_ (U.ι ⁻¹ᵁ V)) :=
    IsZariskiLocalAtTarget.restrict (P := MorphismProperty.isomorphisms Scheme) (inferInstanceAs (IsIso (f ∣_ U))) _
  have h2 : IsIso (f ∣_ U.ι ''ᵁ (U.ι ⁻¹ᵁ V)) :=
    ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff (morphismRestrictRestrict f U (U.ι ⁻¹ᵁ V))).mp h1
  have h3 : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
    ext x
    simp only [Scheme.Hom.coe_image, Scheme.Hom.coe_preimage, Set.mem_image, Set.mem_preimage, SetLike.mem_coe]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hVU hx⟩, hx, rfl⟩
  exact ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff (morphismRestrictEq f h3)).mp h2

end

theorem exists_dense_isIso_open_of_isNormalizedBlowup {S W : Scheme.{u}} {π : W ⟶ S} {I : S.IdealSheafData} (h : Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup π I)
    (hI : Dense ((I.support : Set S)ᶜ)) :
    ∃ V : S.Opens, IsIso (π ∣_ V) ∧ Dense (V : Set S) ∧ Dense ((π ⁻¹ᵁ V : W.Opens) : Set W) ∧
      (V : Set S) ⊆ (I.support : Set S)ᶜ := by
  obtain ⟨B, b, ν, hb, rfl, -, -, U, hUd, hνU, hνUd⟩ := h
  have hbO : IsIso (b ∣_ I.support.compl) := Desingularization.Blowup.blowupIsIsoOffCenter _ _ b I hb
  have hbd : Dense (b ⁻¹' (I.support : Set S)ᶜ) := by
    have := dense_compl_support_of_isEffectiveCartier hb.1
    rwa [Scheme.IdealSheafData.support_comap] at this
  set Q : Set B := (U : Set B) ∩ b ⁻¹' (I.support : Set S)ᶜ with hQ
  have hQd : Dense Q := hUd.inter_of_isOpen_left hbd U.isOpen
  have hQo : IsOpen Q := U.isOpen.inter (I.support.isClosed.isOpen_compl.preimage b.continuous)
  have hQO : Q ⊆ (b ⁻¹ᵁ I.support.compl : Set B) := Set.inter_subset_right
  let V : S.Opens := ⟨b '' Q, isOpen_image_of_isIso_restrict b I.support.compl hQo hQO⟩
  have hVpre : (b ⁻¹ᵁ V : Set B) = Q := preimage_image_of_isIso_restrict b I.support.compl hQO
  have hVO : V ≤ I.support.compl := by
    rintro _ ⟨q, hq, rfl⟩
    exact hq.2
  have hbV : IsIso (b ∣_ V) := isIso_restrict_of_le b I.support.compl hVO
  have hνV : IsIso (ν ∣_ b ⁻¹ᵁ V) := by
    refine isIso_restrict_of_le ν U ?_
    intro x hx
    have : x ∈ (b ⁻¹ᵁ V : Set B) := hx
    rw [hVpre] at this
    exact this.1
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' hνV hbV
  · exact dense_image_of_isIso_restrict b I.support.compl hI hQd
  · have hpre : (((ν ≫ b) ⁻¹ᵁ V : W.Opens) : Set W) = ν ⁻¹' Q := by
      ext w
      simp only [SetLike.mem_coe, Scheme.Hom.mem_preimage, Scheme.Hom.comp_apply, Set.mem_preimage]
      rw [← hVpre]
      rfl
    rw [hpre]
    exact dense_preimage_of_isIso_restrict ν U hνUd hQd
  · exact hVO

theorem support_composedIdeal_subset {X W₁ : Scheme.{u}} (π₁ : W₁ ⟶ X) [QuasiCompact π₁] (I : X.IdealSheafData)
    (J : W₁.IdealSheafData) (hsupp : (J.support : Set W₁) ⊆ (I.comap π₁).support) (d : ℕ) :
    ((composedIdeal π₁ I J d).support : Set X) ⊆ I.support := by
  intro x hx
  have hK : ((composedIdeal π₁ I J d).support : Set X) =
      closure (Set.range ((((I.comap π₁) ^ d * J).subschemeι ≫ π₁))) :=
    Scheme.Hom.support_ker _
  rw [hK] at hx
  refine closure_minimal ?_ I.support.isClosed hx
  rintro _ ⟨w, rfl⟩
  have hw : ((I.comap π₁) ^ d * J).subschemeι w ∈ (((I.comap π₁) ^ d * J).support : Set W₁) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨w, rfl⟩
  have hw' : ((I.comap π₁) ^ d * J).subschemeι w ∈ ((I.comap π₁).support : Set W₁) := by
    rw [Scheme.IdealSheafData.support_mul] at hw
    rcases hw with hw | hw
    · cases d with
      | zero => simp at hw
      | succ n => rwa [Scheme.IdealSheafData.support_pow_succ] at hw
    · exact hsupp hw
  rw [Scheme.IdealSheafData.support_comap] at hw'
  rw [Scheme.Hom.comp_apply]
  exact hw'

theorem dense_compl_support_of_isNowhereDense {X : Scheme.{u}} (I : X.IdealSheafData)
    (hI : IsNowhereDense (I.support : Set X)) : Dense ((I.support : Set X)ᶜ) := by
  have hI' := hI
  rw [IsNowhereDense, I.support.isClosed.closure_eq] at hI'
  exact interior_eq_empty_iff_dense_compl.mp hI'

theorem composition_dense : CompositionDense.{u} := by
  intro X W₁ W₂ π₁ π₂ I J h d B b ν hb hνb
  obtain ⟨-, -, hπ₁, hIn, hJn, -, hsupp, h₁, h₂⟩ := h
  obtain ⟨V₁, hV₁iso, hV₁d, hV₁pre, hV₁I⟩ :=
    exists_dense_isIso_open_of_isNormalizedBlowup h₁ (dense_compl_support_of_isNowhereDense I hIn)
  obtain ⟨V₂, hV₂iso, hV₂d, hV₂pre, -⟩ :=
    exists_dense_isIso_open_of_isNormalizedBlowup h₂ (dense_compl_support_of_isNowhereDense J hJn)
  set K := composedIdeal π₁ I J d with hKdef
  have hKI : (K.support : Set X) ⊆ I.support := support_composedIdeal_subset π₁ I J hsupp d
  have hbK : IsIso (b ∣_ K.support.compl) := Desingularization.Blowup.blowupIsIsoOffCenter _ _ b K hb
  have hbd : Dense (b ⁻¹' (K.support : Set X)ᶜ) := by
    have := dense_compl_support_of_isEffectiveCartier hb.1
    rwa [Scheme.IdealSheafData.support_comap] at this
  
  set Q : Set W₁ := (π₁ ⁻¹ᵁ V₁ : Set W₁) ∩ (V₂ : Set W₁) with hQ
  have hQo : IsOpen Q := (π₁ ⁻¹ᵁ V₁).isOpen.inter V₂.isOpen
  have hQd : Dense Q := hV₁pre.inter_of_isOpen_left hV₂d (π₁ ⁻¹ᵁ V₁).isOpen
  have hQV₁ : Q ⊆ (π₁ ⁻¹ᵁ V₁ : Set W₁) := Set.inter_subset_left
  let V : X.Opens := ⟨π₁ '' Q, isOpen_image_of_isIso_restrict π₁ V₁ hQo hQV₁⟩
  have hVpre : (π₁ ⁻¹ᵁ V : Set W₁) = Q := preimage_image_of_isIso_restrict π₁ V₁ hQV₁
  have hVV₁ : V ≤ V₁ := by
    rintro _ ⟨q, hq, rfl⟩
    exact hq.1
  have hVK : V ≤ K.support.compl := by
    intro x hx
    have hx1 : x ∈ (V₁ : Set X) := hVV₁ hx
    intro hxK
    exact hV₁I hx1 (hKI hxK)
  have hπ₁V : IsIso (π₁ ∣_ V) := isIso_restrict_of_le π₁ V₁ hVV₁
  have hπ₂V : IsIso (π₂ ∣_ π₁ ⁻¹ᵁ V) := by
    refine isIso_restrict_of_le π₂ V₂ ?_
    intro x hx
    have : x ∈ (π₁ ⁻¹ᵁ V : Set W₁) := hx
    rw [hVpre] at this
    exact this.2
  have hbV : IsIso (b ∣_ V) := isIso_restrict_of_le b K.support.compl hVK
  have hcomp : IsIso ((π₂ ≫ π₁) ∣_ V) := by
    rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' hπ₂V hπ₁V
  refine ⟨b ⁻¹ᵁ V, ?_, ?_, ?_⟩
  · exact dense_preimage_of_isIso_restrict b K.support.compl hbd
      (dense_image_of_isIso_restrict π₁ V₁ hV₁d hQd)
  · rw [← hνb, morphismRestrict_comp] at hcomp
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ (ν ∣_ b ⁻¹ᵁ V) (b ∣_ V) hbV hcomp
  · have hpre : ((ν ⁻¹ᵁ (b ⁻¹ᵁ V) : W₂.Opens) : Set W₂) = π₂ ⁻¹' Q := by
      ext w
      have hw : b (ν w) = π₁ (π₂ w) := by
        rw [← Scheme.Hom.comp_apply, hνb, Scheme.Hom.comp_apply]
      simp only [SetLike.mem_coe, Scheme.Hom.mem_preimage, Set.mem_preimage]
      rw [hw, ← hVpre]
      rfl
    rw [hpre]
    exact dense_preimage_of_isIso_restrict π₂ V₂ hV₂pre hQd

end Desingularization.FunctorialResolution.Composition
