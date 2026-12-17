import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryParameter.PulledBackParameter
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.UnitWeights
open DirectSum

universe u

section

section
variable {R : Type u} [CommRing R] (𝒜 : ℤ → AddSubgroup R)

@[reducible] noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.gradedRingOfInternal (hI : DirectSum.IsInternal 𝒜) (hM : SetLike.GradedMonoid 𝒜) : GradedRing 𝒜 :=
  { hM, hI.chooseDecomposition with }

variable [GradedRing 𝒜]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.eq_zero_of_decompose_eq_zero {x : R} (h : ∀ j, (decompose 𝒜 x j : R) = 0) : x = 0 := by
  have : decompose 𝒜 x = 0 := by
    ext j
    simpa using h j
  simpa using congrArg (decompose 𝒜).symm this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.exists_decompose_not_mem_of_not_mem (P : Ideal R) {u : R} (hu : u ∉ P) : ∃ l, (decompose 𝒜 u l : R) ∉ P := by
  classical
  by_contra hc
  simp only [not_exists, not_not] at hc
  apply hu
  rw [← DirectSum.sum_support_decompose 𝒜 u]
  exact Ideal.sum_mem _ (fun j _ => hc j)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.unit_inv_mem_neg {w : R} {d : ℤ} (hw : IsUnit w) (hwd : w ∈ 𝒜 d) : (hw.unit⁻¹ : Rˣ).1 ∈ 𝒜 (-d) := by
  set v := (hw.unit⁻¹ : Rˣ).1 with hv
  have hwv : w * v = 1 := by simp [hv]
  have hcomp : ∀ j, j ≠ -d → (decompose 𝒜 v j : R) = 0 := by
    intro j hj
    have h1 : (decompose 𝒜 (w * v) (d + j) : R) = w * decompose 𝒜 v j :=
      coe_decompose_mul_add_of_left_mem 𝒜 hwd
    rw [hwv] at h1
    have h0 : (decompose 𝒜 (1 : R) (d + j) : R) = 0 := by
      rw [decompose_of_mem_ne 𝒜 SetLike.GradedOne.one_mem]
      omega
    rw [h0] at h1
    have := congrArg (fun x => (hw.unit⁻¹ : Rˣ).1 * x) h1
    simpa [← mul_assoc] using this.symm
  have : v - decompose 𝒜 v (-d) = 0 := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.eq_zero_of_decompose_eq_zero 𝒜
    intro j
    rw [decompose_sub]
    by_cases hj : j = -d
    · subst hj
      simp
    · have h0 := DirectSum.of_eq_of_ne (β := fun i => 𝒜 i) (-d) j (decompose 𝒜 v (-d)) hj
      simp [hcomp j hj, h0]
  rw [sub_eq_zero] at this
  rw [this]
  exact SetLike.coe_mem _

end

section
variable {R : Type u} [CommRing R] (𝒜 : ℤ → AddSubgroup R) [GradedRing 𝒜]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.exists_unit_of_weight_multiple {w : R} {r0 : ℕ} (hw : IsUnit w) (hwd : w ∈ 𝒜 (-(r0 : ℤ))) (m : ℤ) :
    ∃ W : R, IsUnit W ∧ W ∈ 𝒜 ((r0 : ℤ) * m) := by
  have hinv := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.unit_inv_mem_neg 𝒜 hw hwd
  rw [neg_neg] at hinv
  rcases le_or_gt 0 m with hm | hm
  · refine ⟨(hw.unit⁻¹ : Rˣ).1 ^ m.toNat, (Units.isUnit _).pow _, ?_⟩
    have := SetLike.pow_mem_graded m.toNat hinv
    convert this using 2
    rw [nsmul_eq_mul]
    push_cast [Int.toNat_of_nonneg hm]
    ring
  · refine ⟨w ^ (-m).toNat, hw.pow _, ?_⟩
    have := SetLike.pow_mem_graded (-m).toNat hwd
    convert this using 2
    rw [nsmul_eq_mul]
    have : ((-m).toNat : ℤ) = -m := Int.toNat_of_nonneg (by omega)
    rw [this]
    ring

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.UnitWeights
