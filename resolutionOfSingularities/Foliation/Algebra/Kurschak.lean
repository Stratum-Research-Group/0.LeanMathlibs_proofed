import Mathlib
import Foliation.Algebra.KurschakStatement
import Foliation.Algebra.HenselianValuationRing

universe u

namespace Foliation.Algebra

open UniformSpace

section
variable {K : Type u} [NormedField K] [IsUltrametricDist K]

theorem completion_isUltrametricDist : IsUltrametricDist (Completion K) := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  intro x y
  induction x, y using UniformSpace.Completion.induction_on₂ with
  | hp =>
    exact isClosed_le (by fun_prop) (by fun_prop)
  | ih a b =>
    rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    exact IsUltrametricDist.isNonarchimedean_norm a b

theorem exists_coe_near_completion (y : Completion K) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : K, ‖y - (x : Completion K)‖ < ε := by
  obtain ⟨x, hx⟩ := (Metric.denseRange_iff.mp UniformSpace.Completion.denseRange_coe) y ε hε
  exact ⟨x, by rwa [dist_eq_norm] at hx⟩

theorem completion_norm_range_eq_and_residue_approx :
    {r : ℝ | ∃ y : Completion K, y ≠ 0 ∧ ‖y‖ = r} = {r : ℝ | ∃ x : K, x ≠ 0 ∧ ‖x‖ = r} ∧
    ∀ y : Completion K, ‖y‖ ≤ 1 → ∃ x : K, ‖x‖ ≤ 1 ∧ ‖(x : Completion K) - y‖ < 1 := by
  have := completion_isUltrametricDist (K := K)
  refine ⟨?_, ?_⟩
  · ext r
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx⟩ := exists_coe_near_completion y (norm_pos_iff.mpr hy)
      have h1 : ‖(x : Completion K)‖ = ‖y‖ := by
        have hne : ‖y‖ ≠ ‖(x : Completion K) - y‖ := by
          rw [norm_sub_rev]; exact hx.ne'
        have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
        rw [add_sub_cancel] at this
        rw [this, max_eq_left (by rw [norm_sub_rev]; exact hx.le)]
      refine ⟨x, ?_, by rw [← h1, UniformSpace.Completion.norm_coe]⟩
      rintro rfl
      simp only [UniformSpace.Completion.coe_zero, norm_zero] at h1
      exact hy (norm_eq_zero.mp h1.symm)
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(x : Completion K), ?_, UniformSpace.Completion.norm_coe x⟩
      intro h
      have : ‖(x : Completion K)‖ = 0 := by rw [h, norm_zero]
      rw [UniformSpace.Completion.norm_coe] at this
      exact hx (norm_eq_zero.mp this)
  · intro y hy
    obtain ⟨x, hx⟩ := exists_coe_near_completion y one_pos
    refine ⟨x, ?_, by rwa [norm_sub_rev]⟩
    rw [← UniformSpace.Completion.norm_coe]
    calc ‖(x : Completion K)‖ = ‖y + ((x : Completion K) - y)‖ := by rw [add_sub_cancel]
      _ ≤ max ‖y‖ ‖(x : Completion K) - y‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le hy (by rw [norm_sub_rev]; exact hx.le)

end

theorem completionSameValueGroupResidueField : CompletionSameValueGroupResidueField.{u} := by
  intro K _ _
  exact completion_norm_range_eq_and_residue_approx

theorem kurschakCompletionAlgClosed : KurschakCompletionAlgClosed.{u} := by
  intro K _ _ _ _
  refine ⟨?_, completion_norm_range_eq_and_residue_approx⟩
  have := completion_isUltrametricDist (K := K)
  obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm K
  let L : NontriviallyNormedField (Completion K) :=
    { (inferInstance : NormedField (Completion K)) with
      non_trivial := ⟨(x : Completion K), by rwa [UniformSpace.Completion.norm_coe]⟩ }
  have : CharZero (Completion K) :=
    charZero_of_injective_algebraMap (algebraMap K (Completion K)).injective
  exact IsAlgClosed.of_denseRange (K := K) (L := Completion K)
    UniformSpace.Completion.denseRange_coe

theorem kurschakHenselianFacts : KurschakHenselianFacts.{u} :=
  ⟨kurschakCompletionAlgClosed, completionSameValueGroupResidueField, valuationRingHenselianOfAlgClosed, unitBallHenselianOfComplete⟩

end Foliation.Algebra
