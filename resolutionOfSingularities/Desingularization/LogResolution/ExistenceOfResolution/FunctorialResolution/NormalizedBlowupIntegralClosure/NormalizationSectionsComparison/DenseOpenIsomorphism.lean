import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.BlowupReducedAndDense
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChange
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.DenseOpenIsomorphism
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.isIso_app_of_le {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) [IsIso (f ∣_ U)] (V : Y.Opens)
    (hV : V ≤ U) : IsIso (f.app V) := by
  have e : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr hV
  have h1 : IsIso ((f ∣_ U).app (U.ι ⁻¹ᵁ V)) := inferInstance
  rw [morphismRestrict_app] at h1
  have h1' : IsIso (f.app (U.ι ''ᵁ (U.ι ⁻¹ᵁ V)) ≫
      X.presheaf.map (eqToHom (image_morphismRestrict_preimage f U (U.ι ⁻¹ᵁ V))).op) := h1
  rw [isIso_comp_right_iff, e] at h1'
  exact h1'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.isIso_stalkMap_of_isIso_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) [IsIso (f ∣_ U)] (x : X)
    (hx : f x ∈ U) : IsIso (f.stalkMap x) := by
  have hiso1 : IsIso ((f ∣_ U).stalkMap ⟨x, hx⟩) :=
    ((isIso_iff_isIso_stalkMap _).mp inferInstance).2 _
  exact ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff
    (morphismRestrictStalkMap f U ⟨x, hx⟩)).mp hiso1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.exists_dense_open_isIso_of_isNormalizedBlowup {S X : Scheme.{u}} [IsReduced S] (π : X ⟶ S) (K : S.IdealSheafData)
    (hK : IsNowhereDense (K.support : Set S)) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π K) :
    ∃ S' : S.Opens, Dense (S' : Set S) ∧ Dense ((π ⁻¹ᵁ S' : X.Opens) : Set X) ∧
      (∀ V : S.Opens, V ≤ S' → IsIso (π.app V)) ∧ (∀ x : X, π x ∈ S' → IsIso (π.stalkMap x)) := by
  obtain ⟨B, b, ν, hbl, rfl, -, -, UB, hUBd, hUBi, hUBpd⟩ := h
  haveI hbC : IsIso (b ∣_ K.support.compl) := _root_.Desingularization.Blowup.blowupIsIsoOffCenter S B b K hbl
  have hbCd : Dense (b ⁻¹' (K.support : Set S)ᶜ) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.blowupReducedAndDense S B b K hbl ‹_›).2
  have hCd : Dense ((K.support : Set S)ᶜ) := by
    rw [← interior_eq_empty_iff_dense_compl]
    exact (K.support.isClosed.isNowhereDense_iff).mp hK
  set C : S.Opens := K.support.compl with hC
  have hCc : (C : Set S) = (K.support : Set S)ᶜ := by simp [hC]
  set f0 : (b ⁻¹ᵁ C : B.Opens).toScheme ⟶ S := (b ⁻¹ᵁ C).ι ≫ b with hf0
  haveI : IsOpenImmersion f0 := by
    rw [hf0, ← morphismRestrict_ι]; infer_instance
  let S' : S.Opens := ⟨f0 '' ((b ⁻¹ᵁ C).ι ⁻¹' (UB : Set B)),
    f0.isOpenEmbedding.isOpenMap _ (UB.2.preimage (b ⁻¹ᵁ C).ι.continuous)⟩
  have hmemS' : ∀ y : B, y ∈ UB → b y ∈ C → b y ∈ S' := fun y hy hyC =>
    ⟨⟨y, hyC⟩, hy, rfl⟩
  have hS'C : S' ≤ C := by
    rintro s ⟨z, -, rfl⟩
    exact z.2
  have hS'UB : ∀ y : B, b y ∈ S' → y ∈ UB := by
    rintro y ⟨z, hz, hzy⟩
    have hyC : y ∈ b ⁻¹ᵁ C := (hzy ▸ hS'C ⟨z, hz, rfl⟩ : b y ∈ C)
    have : z = ⟨y, hyC⟩ := f0.isOpenEmbedding.injective hzy
    subst this
    exact hz
  refine ⟨S', ?_, ?_, ?_, ?_⟩
  · rw [dense_iff_inter_open]
    rintro O hO hne
    obtain ⟨c, hcO, hcC⟩ := hCd.inter_open_nonempty O hO hne
    obtain ⟨y', hy'⟩ := (b ∣_ C).surjective ⟨c, by rw [← SetLike.mem_coe, hCc]; exact hcC⟩
    have hby : b y'.1 = c := by
      rw [← morphismRestrict_base_coe, hy']
    obtain ⟨y, hyO, hyU⟩ := hUBd.inter_open_nonempty (b ⁻¹' (O ∩ (C : Set S)))
      (b.continuous.isOpen_preimage _ (hO.inter C.2))
      ⟨y'.1, by show b y'.1 ∈ O ∩ (C : Set S); rw [hby]; exact ⟨hcO, by rw [hCc]; exact hcC⟩⟩
    exact ⟨b y, hyO.1, hmemS' y hyU hyO.2⟩
  · rw [dense_iff_inter_open]
    rintro O hO hne
    obtain ⟨w, hwO, hwU⟩ := hUBpd.inter_open_nonempty O hO hne
    set g : (ν ⁻¹ᵁ UB : X.Opens).toScheme ⟶ B := (ν ⁻¹ᵁ UB).ι ≫ ν with hg
    haveI : IsOpenImmersion g := by
      rw [hg, ← morphismRestrict_ι]; infer_instance
    have hT : IsOpen (g '' ((ν ⁻¹ᵁ UB).ι ⁻¹' O)) :=
      g.isOpenEmbedding.isOpenMap _ (hO.preimage (ν ⁻¹ᵁ UB).ι.continuous)
    obtain ⟨t, ⟨z, hzO, rfl⟩, htC⟩ := hbCd.inter_open_nonempty _ hT ⟨g ⟨w, hwU⟩, ⟨w, hwU⟩, hwO, rfl⟩
    refine ⟨z.1, hzO, ?_⟩
    show b (ν z.1) ∈ S'
    exact hmemS' (ν z.1) z.2 (by rw [← SetLike.mem_coe, hCc]; exact htC)
  · intro V hV
    rw [Scheme.Hom.comp_app]
    have h1 : IsIso (b.app V) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.isIso_app_of_le b C V (hV.trans hS'C)
    have h2 : IsIso (ν.app (b ⁻¹ᵁ V)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.isIso_app_of_le ν UB _ (fun y hy => hS'UB y (hV hy))
    exact IsIso.comp_isIso' h1 h2
  · intro x hx
    rw [Scheme.Hom.stalkMap_comp]
    have h1 : IsIso (b.stalkMap (ν x)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.isIso_stalkMap_of_isIso_restrict b C (ν x) (hS'C hx)
    have h2 : IsIso (ν.stalkMap x) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.isIso_stalkMap_of_isIso_restrict ν UB x (hS'UB (ν x) hx)
    exact IsIso.comp_isIso' h1 h2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.DenseOpenIsomorphism
