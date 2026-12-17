import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.ReducedBlowup
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme

universe u

namespace Desingularization.FunctorialResolution.CanonicalNormalization

theorem isIso_app_of_le_of_isIso_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) [IsIso (f ∣_ U)] (V : Y.Opens)
    (hV : V ≤ U) : IsIso (f.app V) := by
  have hW : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr hV
  have key : IsIso (f.app (U.ι ''ᵁ (U.ι ⁻¹ᵁ V)) ≫
      X.presheaf.map (eqToHom (image_morphismRestrict_preimage f U (U.ι ⁻¹ᵁ V))).op) := by
    have k0 : IsIso ((f ∣_ U).app (U.ι ⁻¹ᵁ V)) := inferInstance
    rw [morphismRestrict_app] at k0
    exact k0
  rw [isIso_comp_right_iff] at key
  rw [hW] at key
  exact key

theorem isIso_stalkMap_of_isIso_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) [IsIso (f ∣_ U)] (x : X)
    (hx : f x ∈ U) : IsIso (f.stalkMap x) := by
  have e := morphismRestrictStalkMap f U ⟨x, hx⟩
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff e).mp
    (((isIso_iff_isIso_stalkMap (f ∣_ U)).mp inferInstance).2 ⟨x, hx⟩)

theorem exists_dense_open_isIso_app {S X : Scheme.{u}} [IsReduced S] (π : X ⟶ S) (K : S.IdealSheafData)
    (hK : IsNowhereDense (K.support : Set S)) (h : Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup π K) :
    ∃ S' : S.Opens, Dense (S' : Set S) ∧ Dense ((π ⁻¹ᵁ S' : X.Opens) : Set X) ∧
      (∀ V : S.Opens, V ≤ S' → IsIso (π.app V)) ∧ (∀ x : X, π x ∈ S' → IsIso (π.stalkMap x)) := by
  unfold Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup at h
  obtain ⟨B, b, ν, hb, rfl, -, -, U, hUd, hUiso, hUpre⟩ := h
  set S₀ : S.Opens := K.support.compl
  have hS₀coe : (S₀ : Set S) = (K.support : Set S)ᶜ := rfl
  haveI hbiso : IsIso (b ∣_ S₀) := Desingularization.Blowup.blowupIsIsoOffCenter _ _ b K hb
  obtain ⟨-, hBdense⟩ := Desingularization.FunctorialResolution.isReduced_of_isBlowup S B b K hb ‹_›
  haveI hj : IsOpenImmersion ((b ⁻¹ᵁ S₀).ι ≫ b) := by
    rw [← morphismRestrict_ι]; infer_instance
  haveI hi : IsOpenImmersion ((ν ⁻¹ᵁ U).ι ≫ ν) := by
    rw [← morphismRestrict_ι]; infer_instance
  have hbinj : ∀ y y' : B, b y ∈ S₀ → b y = b y' → y = y' := by
    intro y y' hy hyy'
    have hy' : y' ∈ b ⁻¹ᵁ S₀ := by
      show b y' ∈ S₀
      rw [← hyy']; exact hy
    have := ((b ⁻¹ᵁ S₀).ι ≫ b).isOpenEmbedding.injective
      (a₁ := (⟨y, hy⟩ : (b ⁻¹ᵁ S₀).toScheme)) (a₂ := ⟨y', hy'⟩) (by exact hyy')
    simpa using congrArg Subtype.val this
  have hbsurj : ∀ s ∈ S₀, ∃ y : B, b y = s := by
    intro s hs
    obtain ⟨z, hz⟩ := (b ∣_ S₀).surjective ⟨s, hs⟩
    refine ⟨z.1, ?_⟩
    have := morphismRestrict_base_coe b S₀ z
    rw [← this, hz]
  let T : Set S := b.base '' ((U : Set B) ∩ b.base ⁻¹' (S₀ : Set S))
  have hTopen : IsOpen T := by
    have hT : T = ((b ⁻¹ᵁ S₀).ι ≫ b).base '' ((b ⁻¹ᵁ S₀).ι.base ⁻¹' (U : Set B)) := by
      ext s
      constructor
      · rintro ⟨y, ⟨hyU, hyS⟩, rfl⟩
        exact ⟨⟨y, hyS⟩, hyU, rfl⟩
      · rintro ⟨z, hzU, rfl⟩
        exact ⟨z.1, ⟨hzU, z.2⟩, rfl⟩
    rw [hT]
    exact ((b ⁻¹ᵁ S₀).ι ≫ b).isOpenEmbedding.isOpenMap _
      (U.2.preimage (b ⁻¹ᵁ S₀).ι.base.hom.continuous)
  let S' : S.Opens := ⟨T, hTopen⟩
  have hS'S₀ : S' ≤ S₀ := by
    rintro _ ⟨y, ⟨-, hy⟩, rfl⟩; exact hy
  have hpreU : ∀ y : B, b y ∈ S' → y ∈ U := by
    rintro y ⟨y', ⟨hy'U, hy'⟩, hyy'⟩
    rw [hbinj y' y hy' hyy'] at hy'U
    exact hy'U
  refine ⟨S', ?_, ?_, ?_, ?_⟩
  · have hS₀d : Dense (S₀ : Set S) := by
      rw [hS₀coe, ← interior_eq_empty_iff_dense_compl]
      simpa [IsNowhereDense, K.support.isClosed.closure_eq] using hK
    rw [dense_iff_inter_open]
    intro O hO hOne
    obtain ⟨s, hsO, hsS₀⟩ := hS₀d.inter_open_nonempty O hO hOne
    obtain ⟨y₀, rfl⟩ := hbsurj s hsS₀
    obtain ⟨y, ⟨hyO, hyS₀⟩, hyU⟩ := hUd.inter_open_nonempty
      (b.base ⁻¹' (O ∩ (S₀ : Set S))) ((hO.inter S₀.2).preimage b.base.hom.continuous) ⟨y₀, hsO, hsS₀⟩
    exact ⟨b y, hyO, y, ⟨hyU, hyS₀⟩, rfl⟩
  · have hsub : ν.base ⁻¹' ((U : Set B) ∩ b.base ⁻¹' (S₀ : Set S)) ⊆
        (((ν ≫ b) ⁻¹ᵁ S' : X.Opens) : Set X) := by
      rintro x ⟨hxU, hxS⟩
      exact ⟨ν x, ⟨hxU, hxS⟩, rfl⟩
    refine Dense.mono hsub ?_
    rw [dense_iff_inter_open]
    intro O hO hOne
    obtain ⟨x₀, hx₀O, hx₀U⟩ := hUpre.inter_open_nonempty O hO hOne
    let W : Set B := ((ν ⁻¹ᵁ U).ι ≫ ν).base '' ((ν ⁻¹ᵁ U).ι.base ⁻¹' O)
    have hWo : IsOpen W := ((ν ⁻¹ᵁ U).ι ≫ ν).isOpenEmbedding.isOpenMap _
      (hO.preimage (ν ⁻¹ᵁ U).ι.base.hom.continuous)
    have hWne : W.Nonempty := ⟨ν x₀, ⟨x₀, hx₀U⟩, hx₀O, rfl⟩
    obtain ⟨y, hyW, hyS⟩ := hBdense.inter_open_nonempty W hWo hWne
    obtain ⟨z, hzO, rfl⟩ := hyW
    exact ⟨z.1, hzO, z.2, hyS⟩
  · intro V hV
    rw [Scheme.Hom.comp_app]
    exact IsIso.comp_isIso' (isIso_app_of_le_of_isIso_restrict b S₀ V (hV.trans hS'S₀))
      (isIso_app_of_le_of_isIso_restrict ν U (b ⁻¹ᵁ V) (fun y hy => hpreU y (hV hy)))
  · intro x hx
    have hx' : b (ν x) ∈ S' := by simpa using hx
    rw [Scheme.Hom.stalkMap_comp]
    exact IsIso.comp_isIso' (isIso_stalkMap_of_isIso_restrict b S₀ (ν x) (hS'S₀ hx'))
      (isIso_stalkMap_of_isIso_restrict ν U x (hpreU _ hx'))

end Desingularization.FunctorialResolution.CanonicalNormalization
