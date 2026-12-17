import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ResolutionOverIntegersInputs
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.BirationalComposition

theorem isIso_restrict_of_le {X Y : Scheme.{u}} (f : X ⟶ Y) {U V : Y.Opens} (hUV : U ≤ V)
    [IsIso (f ∣_ V)] : IsIso (f ∣_ U) := by
  have e : V.ι ''ᵁ (V.ι ⁻¹ᵁ U) = U := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr hUV]
  have h0 : MorphismProperty.isomorphisms Scheme (f ∣_ V ∣_ (V.ι ⁻¹ᵁ U)) :=
    (inferInstance : IsIso (f ∣_ V ∣_ (V.ι ⁻¹ᵁ U)))
  exact (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
    (morphismRestrictRestrict f V (V.ι ⁻¹ᵁ U) ≪≫ morphismRestrictEq f e)).mp h0

theorem injOn_preimage_of_isIso_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) [IsIso (f ∣_ U)]
    {a b : X} (ha : a ∈ f ⁻¹ᵁ U) (hb : b ∈ f ⁻¹ᵁ U) (h : f a = f b) : a = b := by
  have hinj : Function.Injective (f ∣_ U) := (f ∣_ U).homeomorph.injective
  let xa : (f ⁻¹ᵁ U).toScheme := ⟨a, ha⟩
  let xb : (f ⁻¹ᵁ U).toScheme := ⟨b, hb⟩
  have h' : (f ∣_ U) xa = (f ∣_ U) xb := Subtype.ext
    ((morphismRestrict_base_coe f U xa).trans (h.trans (morphismRestrict_base_coe f U xb).symm))
  exact congrArg Subtype.val (hinj h')

theorem preimage_nonempty_of_isIso_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) [IsIso (f ∣_ U)]
    (hU : (U : Set Y).Nonempty) : ((f ⁻¹ᵁ U : X.Opens) : Set X).Nonempty := by
  obtain ⟨y, hy⟩ := hU
  obtain ⟨x, -⟩ := (f ∣_ U).homeomorph.surjective ⟨y, hy⟩
  exact ⟨x.1, x.2⟩

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.BirationalComposition

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution

open Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.BirationalComposition

theorem properBirationalComp : ProperBirationalComp.{u} := by
  intro X₀ X₁ X₂ π₀ π₁ hirr h₀ h₁
  obtain ⟨hp₀, U₀, hU₀, hi₀⟩ := h₀
  obtain ⟨hp₁, U₁, hU₁, hi₁⟩ := h₁
  have := hp₀
  have := hp₁
  have := hi₀
  have := hi₁
  refine ⟨inferInstance, ?_⟩
  have hZ : IsClosed (π₀ '' (U₁ : Set X₁)ᶜ) := π₀.isClosedMap _ U₁.isOpen.isClosed_compl
  let U : X₀.Opens := U₀ ⊓ ⟨(π₀ '' (U₁ : Set X₁)ᶜ)ᶜ, hZ.isOpen_compl⟩
  have hpre : π₀ ⁻¹ᵁ U ≤ U₁ := by
    intro x hx
    by_contra hx1
    exact hx.2 ⟨x, hx1, rfl⟩
  obtain ⟨x₁, hxa, hxb⟩ : ((π₀ ⁻¹ᵁ U₀ : X₁.Opens) ∩ (U₁ : Set X₁) : Set X₁).Nonempty :=
    nonempty_preirreducible_inter (π₀ ⁻¹ᵁ U₀).isOpen U₁.isOpen (preimage_nonempty_of_isIso_restrict π₀ U₀ hU₀) hU₁
  have hxU : π₀ x₁ ∈ U := by
    refine ⟨hxa, ?_⟩
    rintro ⟨y, hy, hyx⟩
    have hyU : y ∈ π₀ ⁻¹ᵁ U₀ := by
      show π₀ y ∈ U₀
      rw [hyx]; exact hxa
    exact hy (injOn_preimage_of_isIso_restrict π₀ U₀ hyU hxa hyx ▸ hxb)
  have hA : IsIso (π₀ ∣_ U) := isIso_restrict_of_le π₀ inf_le_left
  have hB : IsIso (π₁ ∣_ (π₀ ⁻¹ᵁ U)) := isIso_restrict_of_le π₁ hpre
  refine ⟨U, ⟨_, hxU⟩, ?_⟩
  rw [morphismRestrict_comp]
  exact IsIso.comp_isIso' hB hA

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution
