import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedSections.NormalOverSmooth
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupSmoothBaseChange
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.normalized_blowup_smooth_base_change (hBF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupFlatBaseChange.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupSmoothBaseChange.{u} := by
  intro X X' W π I f _ _ ⟨B, b, ν, hb, hνb, hfin, hW, U, hUd, hUi, hUW⟩
  have : Smooth (pullback.fst π f) :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback π f).flip ‹Smooth f›
  have : Smooth (pullback.fst b f) :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback b f).flip ‹Smooth f›
  let ν' : pullback π f ⟶ pullback b f :=
    pullback.map π f b f ν (𝟙 X') (𝟙 X) (by simp [hνb]) (by simp)
  have hν'1 : ν' ≫ pullback.fst b f = pullback.fst π f ≫ ν := pullback.lift_fst _ _ _
  have hν'2 : ν' ≫ pullback.snd b f = pullback.snd π f := by
    simp only [ν', pullback.map, Category.comp_id]; exact pullback.lift_snd _ _ _
  have hsq : IsPullback ν' (pullback.fst π f) (pullback.fst b f) ν := by
    refine IsPullback.of_right (h₁₂ := pullback.snd b f) (h₂₂ := b) (v₁₃ := f) ?_ hν'1
      (IsPullback.of_hasPullback b f).flip
    rw [hν'2, hνb]
    exact (IsPullback.of_hasPullback π f).flip
  refine ⟨pullback b f, pullback.snd b f, ν', hBF X X' B b I f hb, hν'2,
    MorphismProperty.of_isPullback (P := @IsFinite) hsq.flip hfin,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedSections.normal_of_smooth_general (pullback.fst π f) hW, pullback.fst b f ⁻¹ᵁ U, ?_, ?_, ?_⟩
  · exact hUd.preimage (pullback.fst b f).isOpenMap
  · have hA : IsPullback ((ν' ⁻¹ᵁ (pullback.fst b f ⁻¹ᵁ U)).ι ≫ pullback.fst π f)
        (ν' ∣_ (pullback.fst b f ⁻¹ᵁ U)) ν ((pullback.fst b f ⁻¹ᵁ U).ι ≫ pullback.fst b f) :=
      (isPullback_morphismRestrict ν' (pullback.fst b f ⁻¹ᵁ U)).flip.paste_horiz hsq.flip
    have hC : IsPullback (pullback.fst (ν ∣_ U) (pullback.fst b f ∣_ U) ≫ (ν ⁻¹ᵁ U).ι)
        (pullback.snd (ν ∣_ U) (pullback.fst b f ∣_ U)) ν
        ((pullback.fst b f ⁻¹ᵁ U).ι ≫ pullback.fst b f) := by
      rw [← morphismRestrict_ι (pullback.fst b f) U]
      exact (IsPullback.of_hasPullback (ν ∣_ U) (pullback.fst b f ∣_ U)).paste_horiz
        (isPullback_morphismRestrict ν U).flip
    have h := hA.isoIsPullback_hom_snd _ _ hC
    rw [← h]
    infer_instance
  · have hset : SetLike.coe (ν' ⁻¹ᵁ (pullback.fst b f ⁻¹ᵁ U)) =
        (pullback.fst π f).base ⁻¹' SetLike.coe (ν ⁻¹ᵁ U) := by
      ext x
      have hx : pullback.fst b f (ν' x) = ν (pullback.fst π f x) := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hν'1]
      simp [hx]
    rw [hset]
    exact hUW.preimage (pullback.fst π f).isOpenMap

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupSmoothBaseChange
