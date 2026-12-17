import Mathlib

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.OrbitGrading

open DirectSum

section
variable {ι ι' A : Type*} [DecidableEq ι] [DecidableEq ι'] [AddCommMonoid ι] [AddCommMonoid ι'] [CommRing A]
  (𝒜 : ι → AddSubgroup A) [GradedRing 𝒜] (f : ι →+ ι')

def coarseGrading (k : ι') : AddSubgroup A where
  carrier := {x | ∀ i, f i ≠ k → (decompose 𝒜 x i : A) = 0}
  zero_mem' := by intro i _; simp
  add_mem' := by
    intro x y hx hy i hi
    have h1 : (decompose 𝒜 x i : A) = 0 := hx i hi
    have h2 : (decompose 𝒜 y i : A) = 0 := hy i hi
    simp [decompose_add, h1, h2]
  neg_mem' := by
    intro x hx i hi
    have h1 : (decompose 𝒜 x i : A) = 0 := hx i hi
    have e : decompose 𝒜 (-x) i = -(decompose 𝒜 x i) := by rw [decompose_neg]; rfl
    rw [e, NegMemClass.coe_neg, h1, neg_zero]

variable {𝒜 f}

theorem mem_coarseGrading_of_mem {i : ι} {x : A} (h : x ∈ 𝒜 i) : x ∈ coarseGrading 𝒜 f (f i) := by
  intro i' hi'
  have : i ≠ i' := fun e => hi' (e ▸ rfl)
  exact decompose_of_mem_ne 𝒜 h this

theorem decompose_mem_coarseGrading (x : A) (i : ι) : (decompose 𝒜 x i : A) ∈ coarseGrading 𝒜 f (f i) :=
  mem_coarseGrading_of_mem (decompose 𝒜 x i).2

theorem eq_of_mem_support_decompose_of_mem_coarseGrading [∀ (i : ι) (x : 𝒜 i), Decidable (x ≠ 0)] {k : ι'} {x : A} (hx : x ∈ coarseGrading 𝒜 f k) :
    ∀ i ∈ (decompose 𝒜 x).support, f i = k := by
  intro i hi
  by_contra h
  apply DFinsupp.mem_support_iff.1 hi
  ext1
  exact hx i h

instance instGradedMonoidCoarseGrading : SetLike.GradedMonoid (coarseGrading 𝒜 f) where
  one_mem := by
    have := mem_coarseGrading_of_mem (f := f) (SetLike.GradedOne.one_mem (A := 𝒜))
    simpa using this
  mul_mem := by
    classical
    intro k k' x y hx hy
    rw [← sum_support_decompose 𝒜 x, ← sum_support_decompose 𝒜 y, Finset.sum_mul]
    refine AddSubgroup.sum_mem _ fun i hi => ?_
    rw [Finset.mul_sum]
    refine AddSubgroup.sum_mem _ fun i' hi' => ?_
    have h := mem_coarseGrading_of_mem (f := f) (SetLike.GradedMul.mul_mem (decompose 𝒜 x i).2 (decompose 𝒜 y i').2)
    rwa [map_add, eq_of_mem_support_decompose_of_mem_coarseGrading hx i hi, eq_of_mem_support_decompose_of_mem_coarseGrading hy i' hi'] at h

theorem decompose_coeAddMonoidHom_coarseGrading_apply (D : ⨁ k, coarseGrading 𝒜 f k) (i : ι) :
    (decompose 𝒜 (DirectSum.coeAddMonoidHom (coarseGrading 𝒜 f) D) i : A) = (decompose 𝒜 (D (f i) : A) i : A) := by
  induction D using DirectSum.induction_on with
  | zero => simp
  | of k x =>
    rw [DirectSum.coeAddMonoidHom_of]
    by_cases h : f i = k
    · subst h; rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ h]
      simp only [ZeroMemClass.coe_zero, decompose_zero, DirectSum.zero_apply]
      exact x.2 i h
  | add D D' h h' =>
    rw [map_add, decompose_add, DirectSum.add_apply, AddMemClass.coe_add, h, h', DirectSum.add_apply,
      AddMemClass.coe_add, decompose_add, DirectSum.add_apply, AddMemClass.coe_add]

theorem coarseGrading_isInternal : IsInternal (coarseGrading 𝒜 f) := by
  constructor
  · intro D1 D2 h
    ext k
    apply (decompose 𝒜).injective
    ext i
    by_cases hk : f i = k
    · subst hk
      have e1 := decompose_coeAddMonoidHom_coarseGrading_apply D1 i
      have e2 := decompose_coeAddMonoidHom_coarseGrading_apply D2 i
      rw [h] at e1
      exact e1.symm.trans e2
    · rw [(D1 k).2 i hk, (D2 k).2 i hk]
  · classical
    intro x
    refine ⟨∑ i ∈ (decompose 𝒜 x).support, DirectSum.of (fun k => coarseGrading 𝒜 f k) (f i)
      ⟨(decompose 𝒜 x i : A), decompose_mem_coarseGrading x i⟩, ?_⟩
    rw [map_sum]
    simp_rw [DirectSum.coeAddMonoidHom_of]
    exact sum_support_decompose 𝒜 x

@[instance_reducible] noncomputable def gradedRingCoarseGrading : GradedRing (coarseGrading 𝒜 f) :=
  { instGradedMonoidCoarseGrading, (coarseGrading_isInternal (𝒜 := 𝒜) (f := f)).chooseDecomposition with }

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.OrbitGrading
