import Mathlib

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition

theorem isIso_morphismRestrict_of_bijective_of_isIso_stalkMap {W X : Scheme.{u}} (π : W ⟶ X) [UniversallyClosed π] (U : X.Opens)
    (hinj : ∀ w w' : W, π w ∈ U → π w = π w' → w = w')
    (hsurj : ∀ x ∈ U, ∃ w, π w = x)
    (hstalk : ∀ w : W, π w ∈ U → IsIso (π.stalkMap w)) : IsIso (π ∣_ U) := by
  have hF : Function.Bijective (π ∣_ U) := by
    constructor
    · intro a b hab
      apply Subtype.ext
      apply hinj a.1 b.1 a.2
      rw [← morphismRestrict_base_coe, ← morphismRestrict_base_coe, hab]
    · intro x
      obtain ⟨w, hw⟩ := hsurj x.1 x.2
      have hwU : w ∈ π ⁻¹ᵁ U := by show π w ∈ U; rw [hw]; exact x.2
      refine ⟨⟨w, hwU⟩, Subtype.ext ?_⟩
      exact (morphismRestrict_base_coe π U ⟨w, hwU⟩).trans hw
  have hopen : IsOpenMap (π ∣_ U) := by
    intro O hO
    have h1 : (π ∣_ U) '' O = ((π ∣_ U) '' Oᶜ)ᶜ := by
      rw [← Set.image_compl_eq hF, compl_compl]
    rw [h1, isOpen_compl_iff]
    exact (π ∣_ U).isClosedMap _ hO.isClosed_compl
  have hemb : IsOpenEmbedding (π ∣_ U) :=
    .of_continuous_injective_isOpenMap (π ∣_ U).continuous hF.1 hopen
  have hst : ∀ x, IsIso ((π ∣_ U).stalkMap x) := fun x => by
    have := hstalk x.1 x.2
    exact ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff
      (morphismRestrictStalkMap π U x)).mpr this
  have : IsOpenImmersion (π ∣_ U) := IsOpenImmersion.of_isIso_stalkMap _ hemb
  have : Surjective (π ∣_ U) := ⟨hF.2⟩
  exact (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, inferInstance⟩

section
variable {W X : Scheme.{u}} (π : W ⟶ X) (U : X.Opens) [IsIso (π ∣_ U)]
include π U

theorem isIso_stalkMap_of_isIso_morphismRestrict (w : W) (hw : π w ∈ U) : IsIso (π.stalkMap w) := by
  have : IsOpenImmersion (π ∣_ U) := inferInstance
  let p : (π ⁻¹ᵁ U).toScheme := ⟨w, hw⟩
  have h : IsIso ((π ∣_ U).stalkMap p) := inferInstance
  exact ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff
    (morphismRestrictStalkMap π U p)).mp h

theorem exists_apply_eq_of_isIso_morphismRestrict (x : X) (hx : x ∈ U) : ∃ w, π w = x := by
  obtain ⟨w, hw⟩ := (π ∣_ U).surjective ⟨x, hx⟩
  exact ⟨w.1, (morphismRestrict_base_coe π U w).symm.trans (congrArg Subtype.val hw)⟩

theorem eq_of_apply_eq_of_isIso_morphismRestrict (w w' : W) (hw : π w ∈ U) (h : π w = π w') : w = w' := by
  have hw' : π w' ∈ U := h ▸ hw
  let p : (π ⁻¹ᵁ U).toScheme := ⟨w, hw⟩
  let p' : (π ⁻¹ᵁ U).toScheme := ⟨w', hw'⟩
  have := (π ∣_ U).isOpenEmbedding.injective (a₁ := p) (a₂ := p')
    (Subtype.ext ((morphismRestrict_base_coe π U p).trans
      (h.trans (morphismRestrict_base_coe π U p').symm)))
  exact congrArg Subtype.val this

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition
