module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Hom.Defs

public section

protected theorem RingHom.map_finsetSum {A B ι : Type*} [NonAssocSemiring A] [NonAssocSemiring B]
    (f : A →+* B) (g : ι → A) (s : Finset ι) :
    f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) :=
  map_sum f g s

protected theorem RingHom.injective_iff_map_eq_zero {A B : Type*} [NonAssocRing A] [NonAssocRing B]
    (f : A →+* B) : Function.Injective f ↔ ∀ a, f a = 0 → a = 0 := by
  constructor
  · intro hf a ha
    exact hf (ha.trans f.map_zero.symm)
  · intro hf a b hab
    apply sub_eq_zero.mp (hf (a - b) ?_)
    rw [f.map_sub, hab, sub_self]
