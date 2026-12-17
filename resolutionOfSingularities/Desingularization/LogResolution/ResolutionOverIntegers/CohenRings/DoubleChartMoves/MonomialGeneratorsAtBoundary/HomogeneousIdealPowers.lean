import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.Ideal.Operations

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.OrbitGrading

open DirectSum

section
variable {ι A : Type*} [AddCommGroup ι] [DecidableEq ι] [CommRing A] (𝒜 : ι → AddSubgroup A) [GradedRing 𝒜]

theorem eq_zero_of_mem_of_mem_of_ne {x : A} {i i' : ι} (h : x ∈ 𝒜 i) (h' : x ∈ 𝒜 i') (hne : i ≠ i') : x = 0 := by
  have h1 : (decompose 𝒜 x i : A) = x := decompose_of_mem_same 𝒜 h
  have h2 : (decompose 𝒜 x i : A) = 0 := decompose_of_mem_ne 𝒜 h' (Ne.symm hne)
  rw [← h1, h2]

theorem inv_mem_neg_of_mul_eq_one {u v : A} {d : ι} (hu : u ∈ 𝒜 d) (huv : u * v = 1) : v ∈ 𝒜 (-d) := by
  classical
  have hcomp : ∀ j, j ≠ -d → (decompose 𝒜 v j : A) = 0 := by
    intro j hj
    have hdj : d + j ≠ 0 := by
      intro h; apply hj; exact eq_neg_of_add_eq_zero_right h
    have h1 : (decompose 𝒜 (u * v) (d + j) : A) = u * decompose 𝒜 v j :=
      coe_decompose_mul_add_of_left_mem 𝒜 hu
    have h0 : (decompose 𝒜 (1 : A) (d + j) : A) = 0 :=
      decompose_of_mem_ne 𝒜 SetLike.GradedOne.one_mem (Ne.symm hdj)
    rw [huv, h0] at h1
    calc (decompose 𝒜 v j : A) = (v * u) * decompose 𝒜 v j := by rw [mul_comm v u, huv, one_mul]
      _ = v * (u * decompose 𝒜 v j) := by ring
      _ = 0 := by rw [← h1, mul_zero]
  rw [← sum_support_decompose 𝒜 v]
  refine sum_mem fun j _ => ?_
  by_cases hj : j = -d
  · subst hj; exact (decompose 𝒜 v (-d)).2
  · rw [hcomp j hj]; exact zero_mem _

theorem mem_of_sub_mem_of_isHomogeneous {I : Ideal A} (hI : I.IsHomogeneous 𝒜) {y w : A} {i i' : ι} (hy : y ∈ 𝒜 i) (hw : w ∈ 𝒜 i')
    (hne : i ≠ i') (h : y - w ∈ I) : y ∈ I := by
  have := hI i h
  rwa [decompose_sub, DirectSum.sub_apply, AddSubgroup.coe_sub, decompose_of_mem_same 𝒜 hy,
    decompose_of_mem_ne 𝒜 hw (Ne.symm hne), sub_zero] at this

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.OrbitGrading
