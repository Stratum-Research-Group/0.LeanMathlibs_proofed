import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.GlobalSections.Integrality
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.GlobalSections.Specialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.GlobalSections.specializes_of_preimage_generic {X Y : Scheme.{u}} (φ : Y ⟶ X) (U0 : X.Opens) [IsIso (φ ∣_ U0)]
    (hD : Dense ((φ ⁻¹ᵁ U0 : Y.Opens) : Set Y)) (U : X.Opens) (η : X) (hη : ∀ z ∈ U, η ⤳ z)
    (y0 : (φ ⁻¹ᵁ U0).toScheme) (hy0 : φ y0.1 = η) : ∀ z ∈ φ ⁻¹ᵁ U, y0.1 ⤳ z := by
  have ha : ∀ z' : (φ ⁻¹ᵁ U0).toScheme, φ z'.1 ∈ U → y0.1 ⤳ z'.1 := by
    intro z' hz'
    have h1 : η ⤳ φ z'.1 := hη _ hz'
    have h2 : (φ ∣_ U0) y0 ⤳ (φ ∣_ U0) z' := by
      apply (U0.isOpenEmbedding'.isInducing.specializes_iff).1
      rw [morphismRestrict_base_coe, morphismRestrict_base_coe, hy0]
      exact h1
    have h3 := h2.map (inv (φ ∣_ U0)).continuous
    have e1 : ∀ w : (φ ⁻¹ᵁ U0).toScheme, (inv (φ ∣_ U0)) ((φ ∣_ U0) w) = w := fun w => by
      rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id]; rfl
    rw [e1, e1] at h3
    exact h3.map continuous_subtype_val
  intro z hz
  have hcl : z ∈ closure ((φ ⁻¹ᵁ U : Set Y) ∩ (φ ⁻¹ᵁ U0 : Set Y)) :=
    hD.open_subset_closure_inter (φ ⁻¹ᵁ U).isOpen hz
  have hsub : (φ ⁻¹ᵁ U : Set Y) ∩ (φ ⁻¹ᵁ U0 : Set Y) ⊆ closure {y0.1} := by
    rintro w ⟨hwU, hwU0⟩
    exact specializes_iff_mem_closure.1 (ha (⟨w, hwU0⟩ : (φ ⁻¹ᵁ U0).toScheme) hwU)
  have hz' := closure_mono hsub hcl
  rw [closure_closure] at hz'
  exact specializes_iff_mem_closure.2 hz'

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.GlobalSections.Specialization
