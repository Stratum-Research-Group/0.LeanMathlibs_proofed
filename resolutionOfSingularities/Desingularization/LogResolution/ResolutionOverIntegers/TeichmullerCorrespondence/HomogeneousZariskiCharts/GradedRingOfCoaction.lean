import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.RingTheory.GradedAlgebra.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedQuotientCoaction
open AddMonoidAlgebra

variable {S : Type*} [CommRing S] {M : Type*} [AddCommMonoid M]

def coactionComponent (ψ : S →+* AddMonoidAlgebra S M) (m : M) : AddSubgroup S where
  carrier := {x | ψ x = single m x}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, ha, hb, single_add]
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [map_neg, ha, single_neg]

theorem mem_coactionComponent_iff (ψ : S →+* AddMonoidAlgebra S M) (m : M) (x : S) :
    x ∈ coactionComponent ψ m ↔ ψ x = single m x := Iff.rfl

instance instGradedMonoidCoactionComponent (ψ : S →+* AddMonoidAlgebra S M) : SetLike.GradedMonoid (coactionComponent ψ) where
  one_mem := by
    show ψ 1 = single 0 1
    rw [map_one]; rfl
  mul_mem := fun i j a b ha hb => by
    show ψ (a * b) = single (i + j) (a * b)
    rw [map_mul, (mem_coactionComponent_iff ψ i a).1 ha, (mem_coactionComponent_iff ψ j b).1 hb, single_mul_single]

variable [DecidableEq M]

theorem coeff_coaction_coeAddMonoidHom (ψ : S →+* AddMonoidAlgebra S M) (y : DirectSum M fun m => coactionComponent ψ m) (m : M) :
    (ψ (DirectSum.coeAddMonoidHom (coactionComponent ψ) y)).coeff m = ((y m : coactionComponent ψ m) : S) := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | of i x =>
    rw [DirectSum.coeAddMonoidHom_of, (mem_coactionComponent_iff ψ i x).1 x.2, coeff_single]
    by_cases h : i = m
    · subst h; simp
    · rw [Finsupp.single_apply, if_neg h, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]; rfl
  | add y z hy hz =>
    rw [map_add, map_add, coeff_add, Finsupp.add_apply, hy, hz, DirectSum.add_apply,
      AddSubgroup.coe_add]

theorem isInternal_coactionComponent (ψ : S →+* AddMonoidAlgebra S M)
    (hε : ∀ x, (ψ x).coeff.sum (fun _ a => a) = x)
    (hΔ : ∀ x m, ψ ((ψ x).coeff m) = single m ((ψ x).coeff m)) :
    DirectSum.IsInternal (coactionComponent ψ) := by
  constructor
  · refine (injective_iff_map_eq_zero (DirectSum.coeAddMonoidHom (coactionComponent ψ))).2 fun y hy => ?_
    ext m
    have := coeff_coaction_coeAddMonoidHom ψ y m
    rw [hy, map_zero, coeff_zero, Finsupp.zero_apply] at this
    simp [← this]
  · intro x
    refine ⟨∑ m ∈ (ψ x).coeff.support,
      DirectSum.of (fun m => coactionComponent ψ m) m ⟨(ψ x).coeff m, hΔ x m⟩, ?_⟩
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    exact hε x

noncomputable def gradedRingOfCoaction (ψ : S →+* AddMonoidAlgebra S M)
    (hε : ∀ x, (ψ x).coeff.sum (fun _ a => a) = x)
    (hΔ : ∀ x m, ψ ((ψ x).coeff m) = single m ((ψ x).coeff m)) : GradedRing (coactionComponent ψ) :=
  { instGradedMonoidCoactionComponent ψ, (isInternal_coactionComponent ψ hε hΔ).chooseDecomposition with }

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedQuotientCoaction
