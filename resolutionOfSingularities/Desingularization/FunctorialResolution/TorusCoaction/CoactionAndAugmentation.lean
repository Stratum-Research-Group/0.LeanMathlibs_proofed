import Mathlib
namespace Desingularization.FunctorialResolution.TorusCoaction

open AddMonoidAlgebra

variable (A : Type*) [CommRing A] (M : Type*) [AddCommGroup M]

noncomputable def coaction : AddMonoidAlgebra A M →ₐ[A] AddMonoidAlgebra (AddMonoidAlgebra A M) M :=
  AddMonoidAlgebra.lift A _ M
    { toFun := fun m => single m.toAdd (single m.toAdd (1 : A))
      map_one' := by simp [AddMonoidAlgebra.one_def]
      map_mul' := fun a b => by simp [single_mul_single] }

noncomputable def constantEmbedding : AddMonoidAlgebra A M →+* AddMonoidAlgebra (AddMonoidAlgebra A M) M :=
  singleZeroRingHom

noncomputable def augmentation : AddMonoidAlgebra A M →ₐ[A] A :=
  AddMonoidAlgebra.lift A A M 1

variable {A M}

@[simp] lemma coaction_single (m : M) (a : A) :
    coaction A M (single m a) = single m (single m a) := by
  simp [coaction, AddMonoidAlgebra.lift_single]

@[simp] lemma constantEmbedding_apply (x : AddMonoidAlgebra A M) : constantEmbedding A M x = single 0 x := rfl

@[simp] lemma augmentation_single (m : M) (a : A) : augmentation A M (single m a) = a := by
  simp [augmentation, AddMonoidAlgebra.lift_single]

end Desingularization.FunctorialResolution.TorusCoaction
