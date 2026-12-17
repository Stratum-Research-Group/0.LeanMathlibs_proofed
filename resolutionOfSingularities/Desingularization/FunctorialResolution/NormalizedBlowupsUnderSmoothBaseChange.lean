import Desingularization.FunctorialResolution.NormalityUnderSmoothMaps
import Desingularization.FunctorialResolution.BlowupFlatPullback
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.FunctorialResolution

theorem normalizedBlowup_smooth_base_change : Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupSmoothBaseChange.{u} := by
  intro X X' W π I f _ _ h
  obtain ⟨B, b, ν, hb, rfl, hfin, hnorm, U, hUd, hiso, hpre⟩ := h
  set g : pullback b f ⟶ B := pullback.fst b f with hg
  set p : pullback (ν ≫ b) f ⟶ W := pullback.fst (ν ≫ b) f with hp
  let ν' : pullback (ν ≫ b) f ⟶ pullback b f :=
    pullback.lift (p ≫ ν) (pullback.snd (ν ≫ b) f) (by simp [hp, pullback.condition])
  have hν'g : ν' ≫ g = p ≫ ν := pullback.lift_fst _ _ _
  have hν's : ν' ≫ pullback.snd b f = pullback.snd (ν ≫ b) f := pullback.lift_snd _ _ _
  have Q : IsPullback p ν' ν g := by
    refine (IsPullback.of_right ?_ hν'g (IsPullback.of_hasPullback b f).flip).flip
    rw [hν's]
    exact (IsPullback.of_hasPullback (ν ≫ b) f).flip
  have hgo : IsOpenMap g.base := g.isOpenMap
  have hpo : IsOpenMap p.base := p.isOpenMap
  refine ⟨pullback b f, pullback.snd b f, ν', isBlowup_pullback_of_flat X X' B b I f hb, hν's, ?_, ?_, g ⁻¹ᵁ U, ?_, ?_, ?_⟩
  · exact MorphismProperty.of_isPullback (P := @IsFinite) Q hfin
  · exact isNormalScheme_of_smooth p hnorm
  · exact hUd.preimage hgo
  · have hpre' : ν' ⁻¹ᵁ g ⁻¹ᵁ U = p ⁻¹ᵁ ν ⁻¹ᵁ U := by
      rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hν'g]
    let L : (ν' ⁻¹ᵁ g ⁻¹ᵁ U).toScheme ⟶ (ν ⁻¹ᵁ U).toScheme := p.resLE (ν ⁻¹ᵁ U) (ν' ⁻¹ᵁ g ⁻¹ᵁ U) hpre'.le
    have hL : L ≫ (ν ⁻¹ᵁ U).ι = (ν' ⁻¹ᵁ g ⁻¹ᵁ U).ι ≫ p := Scheme.Hom.resLE_comp_ι _ _
    have big := (isPullback_morphismRestrict ν' (g ⁻¹ᵁ U)).flip.paste_horiz Q
    have hsq : L ≫ ν ∣_ U = ν' ∣_ (g ⁻¹ᵁ U) ≫ g ∣_ U := by
      rw [← cancel_mono U.ι, Category.assoc, Category.assoc, morphismRestrict_ι, morphismRestrict_ι,
        ← Category.assoc, hL, ← Category.assoc, morphismRestrict_ι, Category.assoc, Category.assoc, hν'g]
    have R : IsPullback L (ν' ∣_ (g ⁻¹ᵁ U)) (ν ∣_ U) (g ∣_ U) := by
      refine IsPullback.of_right ?_ hsq (isPullback_morphismRestrict ν U).flip
      rw [hL, morphismRestrict_ι]
      exact big
    exact MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms Scheme) R hiso
  · have : ν' ⁻¹ᵁ g ⁻¹ᵁ U = p ⁻¹ᵁ ν ⁻¹ᵁ U := by
      rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hν'g]
    rw [this]
    exact hpre.preimage hpo

end Desingularization.FunctorialResolution
