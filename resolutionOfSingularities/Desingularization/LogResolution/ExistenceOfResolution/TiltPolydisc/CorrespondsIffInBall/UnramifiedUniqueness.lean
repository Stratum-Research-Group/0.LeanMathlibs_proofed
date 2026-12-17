import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall.UnramifiedUniqueness
section

open TensorProduct

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall.algHom_eq_of_formallyUnramified_of_sub_mem {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra.FormallyUnramified R S] [Algebra.EssFiniteType R S]
    (f g : S →ₐ[R] T) (M : Ideal T) (hM : ∀ x, x - 1 ∈ M → IsUnit x)
    (hfg : ∀ s, f s - g s ∈ M) : f = g := by
  obtain ⟨t, ht1, ht2⟩ :=
    (Algebra.FormallyUnramified.iff_exists_tensorProduct (R := R) (S := S)).1 inferInstance
  set h := Algebra.TensorProduct.productMap f g with hh
  have key : ∀ x : S ⊗[R] S, h x - f (Algebra.TensorProduct.lmul' R x) ∈ M := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [hh, Algebra.TensorProduct.productMap_apply_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
        map_mul]
      have e : f a * g b - f a * f b = -(f a * (f b - g b)) := by ring
      rw [e]
      exact M.neg_mem (M.mul_mem_left _ (hfg b))
    | add x y hx hy =>
      have e : h (x + y) - f (Algebra.TensorProduct.lmul' R (x + y)) =
          (h x - f (Algebra.TensorProduct.lmul' R x)) +
            (h y - f (Algebra.TensorProduct.lmul' R y)) := by
        rw [map_add, map_add, map_add]; ring
      rw [e]
      exact M.add_mem hx hy
  have hu : IsUnit (h t) := by
    apply hM
    have k := key t
    rwa [ht2, map_one] at k
  ext s
  have h0 := congrArg h (ht1 s)
  rw [map_mul, map_sub, hh, Algebra.TensorProduct.productMap_apply_tmul,
    Algebra.TensorProduct.productMap_apply_tmul, map_one, map_one, one_mul, mul_one, map_zero,
    ← hh] at h0
  have k := (hu.mul_left_eq_zero).1 h0
  exact (sub_eq_zero.1 k).symm

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall.UnramifiedUniqueness
