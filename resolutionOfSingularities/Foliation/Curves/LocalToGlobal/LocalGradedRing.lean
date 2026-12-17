import Mathlib

namespace Foliation.Curves.LocalToGlobal

open DirectSum IsLocalRing

variable {R Ξ : Type*} [CommRing R] [AddCommGroup Ξ] [DecidableEq Ξ]
  (𝒜 : Ξ → AddSubgroup R) [GradedRing 𝒜]

def maximalIdealDegreeZero [IsLocalRing (𝒜 0)] : AddSubgroup R :=
  (maximalIdeal (𝒜 0)).toAddSubgroup.map (𝒜 0).subtype

variable {𝒜}

theorem coe_mem_maximalIdealDegreeZero_iff [IsLocalRing (𝒜 0)] (z : 𝒜 0) : (z : R) ∈ maximalIdealDegreeZero 𝒜 ↔ z ∈ maximalIdeal (𝒜 0) := by
  constructor
  · rintro ⟨w, hw, hwz⟩
    have : w = z := Subtype.ext hwz
    rw [← this]; exact hw
  · intro hz; exact ⟨z, hz, rfl⟩

theorem mem_degreeZero_of_mem_maximalIdealDegreeZero [IsLocalRing (𝒜 0)] {y : R} (hy : y ∈ maximalIdealDegreeZero 𝒜) : y ∈ 𝒜 0 := by
  obtain ⟨w, _, rfl⟩ := hy; exact w.2

theorem mul_mem_maximalIdealDegreeZero [IsLocalRing (𝒜 0)] {a y : R} (ha : a ∈ 𝒜 0) (hy : y ∈ maximalIdealDegreeZero 𝒜) : a * y ∈ maximalIdealDegreeZero 𝒜 := by
  obtain ⟨w, hw, rfl⟩ := hy
  have := (coe_mem_maximalIdealDegreeZero_iff (𝒜 := 𝒜) (⟨a, ha⟩ * w)).mpr (Ideal.mul_mem_left _ _ hw)
  simpa using this

theorem mem_maximalIdealDegreeZero_of_pow_mem [IsLocalRing (𝒜 0)] (m : ℕ) {z : R} (hz : z ∈ 𝒜 0) (hzm : z ^ m ∈ maximalIdealDegreeZero 𝒜) :
    z ∈ maximalIdealDegreeZero 𝒜 := by
  have hzm' : (⟨z, hz⟩ : 𝒜 0) ^ m ∈ maximalIdeal (𝒜 0) := by
    rw [← coe_mem_maximalIdealDegreeZero_iff]; simpa using hzm
  rw [show z = ((⟨z, hz⟩ : 𝒜 0) : R) from rfl, coe_mem_maximalIdealDegreeZero_iff]
  by_contra hn
  rw [mem_maximalIdeal, mem_nonunits_iff, not_not] at hn
  exact (mem_maximalIdeal _).mp hzm' (hn.pow m)

structure HasNonunitHomogeneousPowers (𝒜 : Ξ → AddSubgroup R) [GradedRing 𝒜] (m : ℕ) : Prop where
  one_le : 1 ≤ m
  hmΞ : ∀ χ : Ξ, m • χ = 0
  pow_mul_ne_one : ∀ χ : Ξ, χ ≠ 0 → ∀ h ∈ 𝒜 χ, ∀ y : 𝒜 0, h ^ m * (y : R) ≠ 1

variable {m : ℕ} (H : HasNonunitHomogeneousPowers 𝒜 m)
include H

theorem pow_mem_degreeZero_of_homogeneous {χ : Ξ} {h : R} (hh : h ∈ 𝒜 χ) : h ^ m ∈ 𝒜 0 := by
  have := SetLike.pow_mem_graded m hh
  rwa [H.hmΞ χ] at this

theorem pow_mem_maximalIdealDegreeZero_of_homogeneous [IsLocalRing (𝒜 0)] {χ : Ξ} (hχ : χ ≠ 0) {h : R} (hh : h ∈ 𝒜 χ) : h ^ m ∈ maximalIdealDegreeZero 𝒜 := by
  rw [show h ^ m = ((⟨h ^ m, pow_mem_degreeZero_of_homogeneous H hh⟩ : 𝒜 0) : R) from rfl, coe_mem_maximalIdealDegreeZero_iff,
    mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  apply H.pow_mul_ne_one χ hχ h hh (u⁻¹ : (𝒜 0)ˣ)
  have : ((u : 𝒜 0) * (u⁻¹ : (𝒜 0)ˣ) : 𝒜 0) = 1 := u.mul_inv
  rw [hu] at this
  exact congrArg Subtype.val this

def gradedMaximalIdeal [IsLocalRing (𝒜 0)] : Ideal R where
  carrier := {x | GradedRing.proj 𝒜 0 x ∈ maximalIdealDegreeZero 𝒜}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, map_add] at *; exact add_mem hx hy
  zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact zero_mem _
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at *
    induction c using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => rw [zero_mul, map_zero]; exact zero_mem _
    | add a b ha hb => rw [add_mul, map_add]; exact add_mem ha hb
    | @homogeneous χ c =>
      have e : GradedRing.proj 𝒜 0 ((c : R) * x) = (c : R) * GradedRing.proj 𝒜 (-χ) x := by
        rw [GradedRing.proj_apply, GradedRing.proj_apply, ← add_neg_cancel χ]
        exact coe_decompose_mul_add_of_left_mem 𝒜 c.2
      rw [e]
      by_cases hχ : χ = 0
      · subst hχ
        rw [neg_zero]; exact mul_mem_maximalIdealDegreeZero c.2 hx
      · have hw : (c : R) * GradedRing.proj 𝒜 (-χ) x ∈ 𝒜 0 := by
          have := SetLike.mul_mem_graded c.2 (by
            rw [GradedRing.proj_apply]; exact (decompose 𝒜 x (-χ)).2 : GradedRing.proj 𝒜 (-χ) x ∈ 𝒜 (-χ))
          rwa [add_neg_cancel] at this
        refine mem_maximalIdealDegreeZero_of_pow_mem m hw ?_
        rw [mul_pow]
        refine mul_mem_maximalIdealDegreeZero (pow_mem_degreeZero_of_homogeneous H c.2) (pow_mem_maximalIdealDegreeZero_of_homogeneous H (neg_ne_zero.mpr hχ) ?_)
        rw [GradedRing.proj_apply]; exact (decompose 𝒜 x (-χ)).2

variable [IsLocalRing (𝒜 0)]

theorem mem_gradedMaximalIdeal_iff (x : R) : x ∈ gradedMaximalIdeal H ↔ GradedRing.proj 𝒜 0 x ∈ maximalIdealDegreeZero 𝒜 := Iff.rfl

omit H in
theorem gradedRing_proj_zero_of_mem_degreeZero {y : R} (hy : y ∈ 𝒜 0) : GradedRing.proj 𝒜 0 y = y := by
  rw [GradedRing.proj_apply]; exact decompose_of_mem_same 𝒜 hy

omit H in
theorem one_notMem_maximalIdealDegreeZero : (1 : R) ∉ maximalIdealDegreeZero 𝒜 := by
  rw [show (1 : R) = ((1 : 𝒜 0) : R) from rfl, coe_mem_maximalIdealDegreeZero_iff]
  exact (maximalIdeal.isMaximal (𝒜 0)).ne_top ∘ (Ideal.eq_top_iff_one _).mpr

theorem gradedMaximalIdeal_isMaximal : (gradedMaximalIdeal H).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, fun J x hle hx hxJ => ?_⟩
  · rw [mem_gradedMaximalIdeal_iff, gradedRing_proj_zero_of_mem_degreeZero SetLike.GradedOne.one_mem]
    exact one_notMem_maximalIdealDegreeZero
  · set u : 𝒜 0 := ⟨GradedRing.proj 𝒜 0 x, by rw [GradedRing.proj_apply]; exact (decompose 𝒜 x 0).2⟩
    have hu : u ∉ maximalIdeal (𝒜 0) := by
      rw [← coe_mem_maximalIdealDegreeZero_iff]; exact hx
    rw [mem_maximalIdeal, mem_nonunits_iff, not_not] at hu
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have hxu : x - (u : R) ∈ gradedMaximalIdeal H := by
      rw [mem_gradedMaximalIdeal_iff, map_sub, gradedRing_proj_zero_of_mem_degreeZero u.2, sub_self]; exact zero_mem _
    have e : (1 : R) = (v : R) * x - (v : R) * (x - (u : R)) := by
      have : ((u * v : 𝒜 0) : R) = 1 := by rw [hv]; rfl
      rw [← this]; push_cast; ring
    rw [e]
    exact J.sub_mem (J.mul_mem_left _ hxJ) (J.mul_mem_left _ (hle hxu))

theorem algebraIsIntegral_degreeZero : Algebra.IsIntegral (𝒜 0) R := by
  classical
  constructor
  intro x
  rw [← sum_support_decompose 𝒜 x]
  refine IsIntegral.sum _ fun χ _ => ?_
  have hh := (decompose 𝒜 x χ).2
  refine IsIntegral.of_pow (by have := H.one_le; omega : 0 < m) ?_
  have : ((decompose 𝒜 x χ : R)) ^ m = algebraMap (𝒜 0) R ⟨_, pow_mem_degreeZero_of_homogeneous H hh⟩ := rfl
  rw [this]; exact isIntegral_algebraMap

theorem gradedMaximalIdeal_le_of_isMaximal (M : Ideal R) [hM : M.IsMaximal] :
    gradedMaximalIdeal H ≤ M := by
  classical
  have := algebraIsIntegral_degreeZero H
  have hc : (M.comap (algebraMap (𝒜 0) R)) = maximalIdeal (𝒜 0) :=
    eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal M)
  have hmO : ∀ y ∈ maximalIdealDegreeZero 𝒜, y ∈ M := by
    rintro _ ⟨w, hw, rfl⟩
    rw [← hc] at hw; exact hw
  intro x hx
  rw [← sum_support_decompose 𝒜 x]
  refine Ideal.sum_mem _ fun χ _ => ?_
  by_cases hχ : χ = 0
  · subst hχ
    have := hmO _ hx
    rwa [GradedRing.proj_apply] at this
  · exact hM.isPrime.mem_of_pow_mem m (hmO _ (pow_mem_maximalIdealDegreeZero_of_homogeneous H hχ (decompose 𝒜 x χ).2))

theorem isLocalRing_of_hasNonunitHomogeneousPowers : IsLocalRing R :=
  IsLocalRing.of_unique_max_ideal ⟨gradedMaximalIdeal H, gradedMaximalIdeal_isMaximal H,
    fun M hM => ((gradedMaximalIdeal_isMaximal H).eq_of_le hM.ne_top
      (@gradedMaximalIdeal_le_of_isMaximal _ _ _ _ _ _ _ _ H _ M hM)).symm⟩

theorem maximalIdeal_eq_gradedMaximalIdeal :
    @maximalIdeal R _ (isLocalRing_of_hasNonunitHomogeneousPowers (𝒜 := 𝒜) H) = gradedMaximalIdeal H := by
  let _ := isLocalRing_of_hasNonunitHomogeneousPowers H
  exact (eq_maximalIdeal (gradedMaximalIdeal_isMaximal H)).symm

theorem mem_maximalIdeal_iff_degreeZero_proj_mem (x : R) :
    x ∈ @maximalIdeal R _ (isLocalRing_of_hasNonunitHomogeneousPowers (𝒜 := 𝒜) H) ↔ decompose 𝒜 x 0 ∈ maximalIdeal (𝒜 0) := by
  rw [maximalIdeal_eq_gradedMaximalIdeal H, mem_gradedMaximalIdeal_iff, GradedRing.proj_apply, coe_mem_maximalIdealDegreeZero_iff]

theorem homogeneous_mem_maximalIdeal_of_ne_zero {χ : Ξ} (hχ : χ ≠ 0) {x : R} (hx : x ∈ 𝒜 χ) :
    x ∈ @maximalIdeal R _ (isLocalRing_of_hasNonunitHomogeneousPowers (𝒜 := 𝒜) H) := by
  rw [maximalIdeal_eq_gradedMaximalIdeal H, mem_gradedMaximalIdeal_iff, GradedRing.proj_apply, decompose_of_mem_ne 𝒜 hx hχ]
  exact zero_mem _

theorem comap_maximalIdeal_degreeZero :
    (@maximalIdeal R _ (isLocalRing_of_hasNonunitHomogeneousPowers (𝒜 := 𝒜) H)).comap (algebraMap (𝒜 0) R) =
      maximalIdeal (𝒜 0) := by
  ext z
  rw [Ideal.mem_comap, maximalIdeal_eq_gradedMaximalIdeal H, mem_gradedMaximalIdeal_iff, SetLike.GradeZero.algebraMap_apply,
    gradedRing_proj_zero_of_mem_degreeZero z.2, coe_mem_maximalIdealDegreeZero_iff]

theorem exists_degreeZero_sub_mem_maximalIdeal (x : R) :
    ∃ z : 𝒜 0, x - algebraMap (𝒜 0) R z ∈ @maximalIdeal R _ (isLocalRing_of_hasNonunitHomogeneousPowers (𝒜 := 𝒜) H) := by
  refine ⟨decompose 𝒜 x 0, ?_⟩
  rw [maximalIdeal_eq_gradedMaximalIdeal H, mem_gradedMaximalIdeal_iff, map_sub, SetLike.GradeZero.algebraMap_apply,
    gradedRing_proj_zero_of_mem_degreeZero (decompose 𝒜 x 0).2, GradedRing.proj_apply, sub_self]
  exact zero_mem _

end Foliation.Curves.LocalToGlobal
