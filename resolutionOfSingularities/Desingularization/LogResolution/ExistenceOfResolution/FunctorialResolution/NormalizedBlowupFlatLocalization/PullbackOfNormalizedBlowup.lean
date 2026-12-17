import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.IdealComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.FlatPullbacks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.BlowupStalkComparison
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.PullbackOfNormalizedBlowup
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.isNormalizedBlowup_pullback_of_flat_preimmersion {X L Xp : Scheme.{u}} [IsLocallyNoetherian X] (f : L ⟶ X) [Flat f]
    [IsPreimmersion f] (π : Xp ⟶ X) (K : X.IdealSheafData) (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π K) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup (pullback.snd π f) (K.comap f) := by
  obtain ⟨B, b, ν, hb, hνb, hfin, hnorm, U, hUd, hUi, hUd'⟩ := hK
  have : LocallyOfFiniteType b := _root_.Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isBlowup_of_isBlowupAlong hb)
  have : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian b
  have : IsLocallyNoetherian Xp := LocallyOfFiniteType.isLocallyNoetherian ν
  have : Flat (pullback.fst π f) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.flat_pullback_fst π f
  have : Flat (pullback.fst b f) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.flat_pullback_fst b f
  have : IsPreimmersion (pullback.fst π f) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.isPreimmersion_pullback_fst π f
  let ν' : pullback π f ⟶ pullback b f :=
    pullback.lift (pullback.fst π f ≫ ν) (pullback.snd π f)
      (by rw [Category.assoc, hνb]; exact pullback.condition)
  have hP : IsPullback (pullback.fst π f) ν' ν (pullback.fst b f) := by
    refine IsPullback.of_bot (v₂₁ := pullback.snd b f) (v₂₂ := b) (h₃₁ := f) ?_
      (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback b f)
    have e1 : ν' ≫ pullback.snd b f = pullback.snd π f := pullback.lift_snd _ _ _
    rw [e1, hνb]
    exact IsPullback.of_hasPullback π f
  set h := pullback.fst b f with hh
  refine ⟨pullback b f, pullback.snd b f, ν', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.blowup_flat_base_change _ _ _ b K f hb, pullback.lift_snd _ _ _,
    MorphismProperty.of_isPullback hP hfin, ?_, h ⁻¹ᵁ U, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.dense_preimage_of_flat h U hUd, ?_, ?_⟩
  · intro x
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isIso_stalkMap_of_flat_of_isPreimmersion (pullback.fst π f) x
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.normal_stalk_of_isIso_stalkMap (pullback.fst π f) x (hnorm _)
  · have s1 := (isPullback_morphismRestrict ν' (h ⁻¹ᵁ U)).flip.paste_horiz hP
    rw [← morphismRestrict_ι] at s1
    have t := (isPullback_morphismRestrict ν U).flip
    have sq := IsPullback.of_right' s1 t
    exact sq.isIso_snd_of_isIso
  · have e : ν' ⁻¹ᵁ (h ⁻¹ᵁ U) = pullback.fst π f ⁻¹ᵁ (ν ⁻¹ᵁ U) := by
      ext x
      change h (ν' x) ∈ U ↔ ν (pullback.fst π f x) ∈ U
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hh, pullback.lift_fst]
    rw [e]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.dense_preimage_of_flat _ _ hUd'

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.PullbackOfNormalizedBlowup
