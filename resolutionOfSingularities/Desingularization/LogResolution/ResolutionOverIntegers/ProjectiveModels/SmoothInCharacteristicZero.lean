import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ResolutionOverIntegersInputs
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.GenericFiberStalks

open Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange

instance instSurjectiveOnStalksSpecMapIntToRat : SurjectiveOnStalks (Spec.map intCastRat.{u}) := by
  rw [SurjectiveOnStalks.Spec_iff, CommRingCat.hom_ofHom]
  refine RingHom.surjectiveOnStalks_of_exists_div fun q => ?_
  refine ⟨⟨q.down.num⟩, ⟨(q.down.den : ℤ)⟩, ?_, ?_⟩
  · refine isUnit_iff_ne_zero.mpr fun h => ?_
    have := congrArg ULift.down h
    simp at this
  · ext
    simp [RingHom.ulift_apply, Rat.den_mul_eq_num]

instance instSurjectiveOnStalksGenericFiberToScheme {X : Scheme.{u}} (s : X ⟶ Spec uliftInt.{u}) :
    SurjectiveOnStalks (genericFiberToScheme s) :=
  MorphismProperty.of_isPullback (P := @SurjectiveOnStalks)
    (IsPullback.of_hasPullback s (Spec.map intCastRat.{u})).flip inferInstance

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.GenericFiberStalks
