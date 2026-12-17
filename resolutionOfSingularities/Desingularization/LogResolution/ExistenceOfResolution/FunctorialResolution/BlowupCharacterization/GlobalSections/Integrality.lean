import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.SectionAndAmplenessConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.IsoOfNormalizedBlowups
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.NormalizationOfOpen
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.GlobalSections.Integrality
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.GlobalSections.isIntegralElem_of_comp_injective {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (e : B →+* C) (he : Function.Injective e) (b : B) (h : (e.comp f).IsIntegralElem (e b)) :
    f.IsIntegralElem b := by
  obtain ⟨p, hm, hp⟩ := h
  refine ⟨p, hm, he ?_⟩
  rw [map_zero, Polynomial.hom_eval₂]
  exact hp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.GlobalSections.isIntegral_app_of_universallyClosed {X Y : Scheme.{u}} (φ : Y ⟶ X) [UniversallyClosed φ] (U : X.Opens) (hU : IsAffineOpen U) :
    (φ.app U).hom.IsIntegral := by
  have : IsAffine U.toScheme := hU
  have h := isIntegral_appTop_of_universallyClosed (φ ∣_ U)
  rw [morphismRestrict_appTop] at h
  have key : (φ.app (U.ι ''ᵁ ⊤)).hom.IsIntegral := by
    intro b
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.GlobalSections.isIntegralElem_of_comp_injective _ (Y.presheaf.map (eqToHom (image_morphismRestrict_preimage φ U ⊤)).op).hom
      (ConcreteCategory.bijective_of_isIso _).1 b ?_
    have := h ((Y.presheaf.map (eqToHom (image_morphismRestrict_preimage φ U ⊤)).op).hom b)
    exact this
  rw [Scheme.Opens.ι_image_top] at key
  exact key

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.GlobalSections.Integrality
