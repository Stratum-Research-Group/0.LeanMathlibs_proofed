import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupIsoOverDenseOpen
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisor
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupComp
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupCompSupplement
namespace Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupIsoOverDenseOpenSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) [IsIso (f ∣_ U)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isOpen_image_of_isIso_restrict {P : Set X} (hP : IsOpen P) (hPU : P ⊆ (f ⁻¹ᵁ U : Set X)) :
    IsOpen (f '' P) := by
  have hP' : IsOpen ((Subtype.val : (f ⁻¹ᵁ U : X.Opens) → X) ⁻¹' P) :=
    hP.preimage continuous_subtype_val
  have h2 := (f ∣_ U).homeomorph.isOpenMap _ hP'
  have h3 := U.2.isOpenMap_subtype_val _ h2
  convert h3 using 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(f ∣_ U) ⟨x, hPU hx⟩, ⟨⟨x, hPU hx⟩, hx, rfl⟩, morphismRestrict_base_coe f U _⟩
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x.1, hx, by simp⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.preimage_image_of_isIso_restrict {P : Set X} (hPU : P ⊆ (f ⁻¹ᵁ U : Set X)) :
    f ⁻¹' (f '' P) = P := by
  ext y
  refine ⟨?_, fun hy => ⟨y, hy, rfl⟩⟩
  rintro ⟨x, hx, hxy⟩
  have hyU : y ∈ f ⁻¹ᵁ U := by
    show f y ∈ U
    rw [← hxy]; exact hPU hx
  have : (⟨x, hPU hx⟩ : (f ⁻¹ᵁ U : X.Opens)) = ⟨y, hyU⟩ := by
    apply (f ∣_ U).homeomorph.injective
    apply Subtype.ext
    have e1 := morphismRestrict_base_coe f U ⟨x, hPU hx⟩
    have e2 := morphismRestrict_base_coe f U ⟨y, hyU⟩
    exact e1.trans (hxy.trans e2.symm)
  have h := congrArg Subtype.val this
  dsimp only at h
  rw [← h]
  exact hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.exists_mem_preimage_eq_of_isIso_restrict {y : Y} (hy : y ∈ U) : ∃ x : X, x ∈ f ⁻¹ᵁ U ∧ f x = y := by
  obtain ⟨x, hx⟩ := (f ∣_ U).homeomorph.surjective ⟨y, hy⟩
  refine ⟨x.1, x.2, ?_⟩
  have := congrArg Subtype.val hx
  simpa using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.dense_preimage_of_isIso_restrict (hpre : Dense (f ⁻¹ᵁ U : Set X)) {O : Set Y} (hOd : Dense O) :
    Dense (f ⁻¹' O) := by
  rw [dense_iff_inter_open]
  intro P hP hPne
  have h1 := hpre.inter_open_nonempty P hP hPne
  have h2 : IsOpen (f '' (P ∩ (f ⁻¹ᵁ U : Set X))) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isOpen_image_of_isIso_restrict f U (hP.inter (f ⁻¹ᵁ U).2) Set.inter_subset_right
  obtain ⟨y, ⟨x, hx, rfl⟩, hyO⟩ := hOd.inter_open_nonempty _ h2 (h1.image f)
  exact ⟨x, hx.1, hyO⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.dense_image_of_isIso_restrict (hU : Dense (U : Set Y)) {O : Set X} (hOd : Dense O) :
    Dense (f '' O) := by
  rw [dense_iff_inter_open]
  intro P hP hPne
  obtain ⟨y, hyP, hyU⟩ := hU.inter_open_nonempty P hP hPne
  obtain ⟨x, -, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.exists_mem_preimage_eq_of_isIso_restrict f U hyU
  obtain ⟨o, hoP, hoO⟩ :=
    hOd.inter_open_nonempty (f ⁻¹' P) (hP.preimage f.continuous) ⟨x, hyP⟩
  exact ⟨f o, hoP, o, hoO, rfl⟩

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.exists_dense_open_isIso_restrict_of_isNormalizedBlowup {S W : Scheme.{u}} {π : W ⟶ S} {I : S.IdealSheafData} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π I)
    (hI : Dense ((I.support : Set S)ᶜ)) :
    ∃ V : S.Opens, IsIso (π ∣_ V) ∧ Dense (V : Set S) ∧ Dense ((π ⁻¹ᵁ V : W.Opens) : Set W) ∧
      (V : Set S) ⊆ (I.support : Set S)ᶜ := by
  obtain ⟨B, b, ν, hb, rfl, -, -, U, hU, hiso, hpre⟩ := h
  have hbiso : IsIso (b ∣_ I.support.compl) := _root_.Desingularization.Blowup.blowupIsIsoOffCenter _ _ b I hb
  have hE : Dense ((b ⁻¹ᵁ I.support.compl : B.Opens) : Set B) := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.dense_compl_support_of_isLocallyPrincipalNonZeroDivisor hb.1
    rw [Scheme.IdealSheafData.support_comap] at this
    exact this
  let O : B.Opens := U ⊓ b ⁻¹ᵁ I.support.compl
  have hOd : Dense (O : Set B) := hU.inter_of_isOpen_left hE U.2
  have hOsub : (O : Set B) ⊆ (b ⁻¹ᵁ I.support.compl : Set B) := Set.inter_subset_right
  let V : S.Opens := ⟨b '' O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isOpen_image_of_isIso_restrict b I.support.compl O.2 hOsub⟩
  have hpreV : b ⁻¹' (V : Set S) = O := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.preimage_image_of_isIso_restrict b I.support.compl hOsub
  have hVsub : V ≤ I.support.compl := by
    rintro _ ⟨x, hx, rfl⟩
    exact hOsub hx
  have hbV : IsIso (b ∣_ V) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isIso_restrict_of_le b I.support.compl hVsub
  have hbVU : b ⁻¹ᵁ V ≤ U := fun x hx => by
    have : x ∈ (O : Set B) := hpreV ▸ hx
    exact this.1
  have hνV : IsIso (ν ∣_ (b ⁻¹ᵁ V)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isIso_restrict_of_le ν U hbVU
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' hνV hbV
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.dense_image_of_isIso_restrict b I.support.compl hI hOd
  · show Dense (ν ⁻¹' (b ⁻¹' (V : Set S)))
    rw [hpreV]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.dense_preimage_of_isIso_restrict ν U hpre hOd
  · exact fun y hy => hVsub hy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.support_kernelOfPowMul_subset {X W₁ : Scheme.{u}} (π₁ : W₁ ⟶ X) [QuasiCompact π₁] (I : X.IdealSheafData)
    (J : W₁.IdealSheafData) (hsupp : (J.support : Set W₁) ⊆ (I.comap π₁).support) (d : ℕ) :
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J d).support : Set X) ⊆ I.support := by
  show ((((I.comap π₁) ^ d * J).map π₁).support : Set X) ⊆ I.support
  rw [Scheme.IdealSheafData.support_map, TopologicalSpace.Closeds.coe_closure]
  refine closure_minimal ?_ I.support.isClosed
  rintro _ ⟨w, hw, rfl⟩
  have hw' : w ∈ ((I.comap π₁).support : Set W₁) := by
    rw [Scheme.IdealSheafData.support_mul] at hw
    rcases hw with hw | hw
    · rcases d with _ | d
      · simp at hw
      · rwa [Scheme.IdealSheafData.support_pow_succ] at hw
    · exact hsupp hw
  rw [Scheme.IdealSheafData.support_comap] at hw'
  exact hw'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.dense_compl_support_of_isNowhereDense {X : Scheme.{u}} (I : X.IdealSheafData)
    (hI : IsNowhereDense (I.support : Set X)) : Dense ((I.support : Set X)ᶜ) := by
  rw [IsNowhereDense, I.support.isClosed.closure_eq, interior_eq_empty_iff_dense_compl] at hI
  exact hI

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.blowupMapIsoOverDenseOpen : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.BlowupMapIsoOverDenseOpen.{u} := by
  intro X W₁ W₂ π₁ π₂ I J hS d B' b' ν' hb' hν
  obtain ⟨hNo, hRed, hPr, hI, hJ, -, hsupp, h₁, h₂⟩ := hS
  obtain ⟨V₁, hV1iso, hV1d, hV1pre, hV1sub⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.exists_dense_open_isIso_restrict_of_isNormalizedBlowup h₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.dense_compl_support_of_isNowhereDense I hI)
  obtain ⟨V₂, hV2iso, hV2d, hV2pre, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.exists_dense_open_isIso_restrict_of_isNormalizedBlowup h₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.dense_compl_support_of_isNowhereDense J hJ)
  let O : W₁.Opens := π₁ ⁻¹ᵁ V₁ ⊓ V₂
  have hOd : Dense (O : Set W₁) := hV1pre.inter_of_isOpen_left hV2d (π₁ ⁻¹ᵁ V₁).2
  have hOsub : (O : Set W₁) ⊆ (π₁ ⁻¹ᵁ V₁ : Set W₁) := Set.inter_subset_left
  let V : X.Opens := ⟨π₁ '' O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isOpen_image_of_isIso_restrict π₁ V₁ O.2 hOsub⟩
  have hpreV : π₁ ⁻¹' (V : Set X) = O := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.preimage_image_of_isIso_restrict π₁ V₁ hOsub
  have hVV1 : V ≤ V₁ := by
    rintro _ ⟨x, hx, rfl⟩
    exact hOsub hx
  have hπ1V : IsIso (π₁ ∣_ V) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isIso_restrict_of_le π₁ V₁ hVV1
  have hπ2V : IsIso (π₂ ∣_ (π₁ ⁻¹ᵁ V)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isIso_restrict_of_le π₂ V₂ (fun x hx => by
    have : x ∈ (O : Set W₁) := hpreV ▸ hx
    exact this.2)
  have hπV : IsIso ((π₂ ≫ π₁) ∣_ V) := by
    rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' hπ2V hπ1V
  have hVd : Dense (V : Set X) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.dense_image_of_isIso_restrict π₁ V₁ hV1d hOd
  have hπpre : Dense (((π₂ ≫ π₁) ⁻¹ᵁ V : W₂.Opens) : Set W₂) := by
    show Dense (π₂ ⁻¹' (π₁ ⁻¹' (V : Set X)))
    rw [hpreV]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.dense_preimage_of_isIso_restrict π₂ V₂ hV2pre hOd
  have hVK : V ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J d).support.compl := fun x hx hxK =>
    hV1sub (hVV1 hx) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.support_kernelOfPowMul_subset π₁ I J hsupp d hxK)
  have hb'iso : IsIso (b' ∣_ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J d).support.compl) :=
    _root_.Desingularization.Blowup.blowupIsIsoOffCenter _ _ b' _ hb'
  have hb'V : IsIso (b' ∣_ V) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isIso_restrict_of_le b' _ hVK
  refine ⟨b' ⁻¹ᵁ V, ?_, ?_, ?_⟩
  · have hE : Dense ((b' ⁻¹ᵁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J d).support.compl : B'.Opens) : Set B') := by
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.dense_compl_support_of_isLocallyPrincipalNonZeroDivisor hb'.1
      rw [Scheme.IdealSheafData.support_comap] at this
      exact this
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.dense_preimage_of_isIso_restrict b' _ hE hVd
  · have key : ∀ g : W₂ ⟶ X, g = π₂ ≫ π₁ → IsIso (g ∣_ V) := by
      rintro g rfl
      exact hπV
    have h := key _ hν
    rw [morphismRestrict_comp] at h
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ (ν' ∣_ b' ⁻¹ᵁ V) (b' ∣_ V) hb'V h
  · have e : ((ν' ⁻¹ᵁ (b' ⁻¹ᵁ V) : W₂.Opens) : Set W₂) =
        (((π₂ ≫ π₁) ⁻¹ᵁ V : W₂.Opens) : Set W₂) := by
      rw [← hν]
      rfl
    rw [e]
    exact hπpre

end

end Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupIsoOverDenseOpenSupplement
