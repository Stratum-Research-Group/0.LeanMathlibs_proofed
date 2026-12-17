import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.Normalization.SemistableModelDefs
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr

theorem smoothOnOpenPullbackSnd : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.SmoothOnOpenPullbackSnd.{u} := by
  intro X S S' f q U₀ hsm
  set g := pullback.snd f q
  set V : S'.Opens := q ⁻¹ᵁ U₀
  have s1 : IsPullback (g ⁻¹ᵁ V).ι (g ∣_ V) g V.ι := (isPullback_morphismRestrict g V).flip
  have s2 : IsPullback (pullback.fst f q) g f q := IsPullback.of_hasPullback f q
  have s3 : IsPullback (f ⁻¹ᵁ U₀).ι (f ∣_ U₀) f U₀.ι := (isPullback_morphismRestrict f U₀).flip
  have hq : V.ι ≫ q = (q ∣_ U₀) ≫ U₀.ι := (morphismRestrict_ι q U₀).symm
  have outer : IsPullback ((g ⁻¹ᵁ V).ι ≫ pullback.fst f q) (g ∣_ V) f ((q ∣_ U₀) ≫ U₀.ι) := by
    rw [← hq]; exact s1.paste_horiz s2
  let h : (g ⁻¹ᵁ V).toScheme ⟶ (f ⁻¹ᵁ U₀).toScheme :=
    s3.lift ((g ⁻¹ᵁ V).ι ≫ pullback.fst f q) ((g ∣_ V) ≫ (q ∣_ U₀))
      (by rw [Category.assoc]; exact outer.w)
  have hh : h ≫ (f ⁻¹ᵁ U₀).ι = (g ⁻¹ᵁ V).ι ≫ pullback.fst f q := s3.lift_fst _ _ _
  have left : IsPullback h (g ∣_ V) (f ∣_ U₀) (q ∣_ U₀) := by
    refine IsPullback.of_right ?_ (s3.lift_snd _ _ _) s3
    rw [hh]; exact outer
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Smooth) left hsm

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
