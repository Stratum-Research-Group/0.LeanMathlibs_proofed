import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedNaturalPresentation
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedBaseChange

section
variable {ι S : Type*} [DecidableEq ι] [AddCommMonoid ι] [CommRing S] (𝒜 : ι → AddSubgroup S)
  [GradedRing 𝒜]

def degreeZeroSubtype : 𝒜 0 →+* S := (SetLike.GradeZero.subring 𝒜).subtype

theorem degreeZeroSubtype_apply (a : 𝒜 0) : degreeZeroSubtype 𝒜 a = (a : S) := rfl

noncomputable abbrev algebraDegreeZero : Algebra (𝒜 0) S := (degreeZeroSubtype 𝒜).toAlgebra

attribute [local instance] algebraDegreeZero

def gradeSubmodule (i : ι) : Submodule (𝒜 0) S where
  carrier := 𝒜 i
  add_mem' := fun ha hb => add_mem ha hb
  zero_mem' := zero_mem _
  smul_mem' := fun a x hx => by
    have h := SetLike.GradedMul.mul_mem a.2 hx
    rw [zero_add] at h
    exact h

instance instGradedMonoidSubmoduleSubtypeMemAddSubgroupOfNatSub0 :
    SetLike.GradedMonoid (gradeSubmodule 𝒜) where
  one_mem := SetLike.GradedOne.one_mem (A := 𝒜)
  mul_mem := fun _ _ _ _ ha hb => SetLike.GradedMul.mul_mem (A := 𝒜) ha hb

noncomputable instance instGradedAlgebraGradeSubmodule : GradedAlgebra (gradeSubmodule 𝒜) where
  decompose' := DirectSum.decompose 𝒜
  left_inv := DirectSum.Decomposition.left_inv (ℳ := 𝒜)
  right_inv := DirectSum.Decomposition.right_inv (ℳ := 𝒜)

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedBaseChange
