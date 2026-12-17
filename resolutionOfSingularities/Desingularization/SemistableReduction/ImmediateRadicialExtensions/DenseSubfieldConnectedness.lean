import Desingularization.SemistableReduction.ImmediateRadicialExtensions.ConnectednessCriterion
import Desingularization.CompleteValuedFields.AmalgamationDefs
open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumSimpleExtension
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower

variable {C N N₂ N' : Type u} [NormedField C] [NormedField N] [NormedField N₂] [NormedField N']
  [IsUltrametricDist N] [IsUltrametricDist N₂] [IsUltrametricDist N']
  [NormedAlgebra C N] [NormedAlgebra C N₂] [NormedAlgebra C N']

theorem exists_tensorMapLeft_approx (f : N →ₐ[C] N₂) (hd : ∀ l : N₂, ∀ ε : ℝ, 0 < ε → ∃ k : N, ‖l - f k‖ < ε)
    (z : N₂ ⊗[C] N') {ε : ℝ} (hε : 0 < ε) :
    ∃ z' : N ⊗[C] N', ∀ y ∈ tensorSpectrum C N₂ N', y (z - tensorMapLeft f z') ≤ ε := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, fun y hy => by simp [map_zero_of_mem_tensorSpectrum hy, hε.le]⟩
  | tmul l b =>
    by_cases hb : b = 0
    · exact ⟨0, fun y hy => by simp [hb, map_zero_of_mem_tensorSpectrum hy, hε.le]⟩
    have hbp : 0 < ‖b‖ := norm_pos_iff.mpr hb
    obtain ⟨k, hk⟩ := hd l (ε / ‖b‖) (div_pos hε hbp)
    refine ⟨k ⊗ₜ b, fun y hy => ?_⟩
    rw [show tensorMapLeft f (k ⊗ₜ[C] b) = f k ⊗ₜ b by simp [tensorMapLeft], ← TensorProduct.sub_tmul, apply_tmul_of_mem_tensorSpectrum hy]
    rw [lt_div_iff₀ hbp] at hk
    exact hk.le
  | add z w hz hw =>
    obtain ⟨z', hz'⟩ := hz
    obtain ⟨w', hw'⟩ := hw
    refine ⟨z' + w', fun y hy => ?_⟩
    rw [map_add, add_sub_add_comm]
    exact (map_add_le_of_mem_tensorSpectrum hy _ _).trans (max_le (hz' y hy) (hw' y hy))

theorem eq_of_comp_tensorMapLeft_eq (f : N →ₐ[C] N₂) (hd : ∀ l : N₂, ∀ ε : ℝ, 0 < ε → ∃ k : N, ‖l - f k‖ < ε)
    {y₁ y₂ : N₂ ⊗[C] N' → ℝ} (h₁ : y₁ ∈ tensorSpectrum C N₂ N') (h₂ : y₂ ∈ tensorSpectrum C N₂ N')
    (h : (fun t => y₁ (tensorMapLeft f t)) = (fun t => y₂ (tensorMapLeft f t))) : y₁ = y₂ := by
  funext z
  have key : ∀ ε : ℝ, 0 < ε → |y₁ z - y₂ z| ≤ 2 * ε := by
    intro ε hε
    obtain ⟨z', hz'⟩ := exists_tensorMapLeft_approx f hd z hε
    have e : y₁ (tensorMapLeft f z') = y₂ (tensorMapLeft f z') := congrFun h z'
    have b1 : ∀ y ∈ tensorSpectrum C N₂ N', |y z - y (tensorMapLeft f z')| ≤ ε := by
      intro y hy
      have a1 := apply_le_max_sub_of_mem_tensorSpectrum hy z (tensorMapLeft f z')
      have a2 := apply_le_max_sub_of_mem_tensorSpectrum hy (tensorMapLeft f z') z
      rw [← neg_sub, map_neg_of_mem_tensorSpectrum hy] at a2
      have := hz' y hy
      rw [abs_le]; constructor
      · rcases le_max_iff.mp a2 with h | h <;> linarith [apply_nonneg_of_mem_tensorSpectrum hy z]
      · rcases le_max_iff.mp a1 with h | h <;> linarith [apply_nonneg_of_mem_tensorSpectrum hy (tensorMapLeft f z')]
    have := b1 y₁ h₁
    have := b1 y₂ h₂
    rw [e] at *
    calc |y₁ z - y₂ z| = |(y₁ z - y₂ (tensorMapLeft f z')) - (y₂ z - y₂ (tensorMapLeft f z'))| := by ring_nf
      _ ≤ |y₁ z - y₂ (tensorMapLeft f z')| + |y₂ z - y₂ (tensorMapLeft f z')| := abs_sub _ _
      _ ≤ 2 * ε := by linarith
  by_contra hne
  have hp : 0 < |y₁ z - y₂ z| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have := key (|y₁ z - y₂ z| / 4) (by positivity)
  linarith

theorem isConnected_tensorSpectrum_of_dense (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (f : N →ₐ[C] N₂) (hf : ∀ a, ‖f a‖ = ‖a‖)
    (hd : ∀ l : N₂, ∀ ε : ℝ, 0 < ε → ∃ k : N, ‖l - f k‖ < ε) (h : IsConnected (tensorSpectrum C N N')) :
    IsConnected (tensorSpectrum C N₂ N') := by
  refine isConnected_of_isCompact_of_isPreconnected_inter_preimage (f := fun (y : N₂ ⊗[C] N' → ℝ) t => y (tensorMapLeft f t))
    (continuous_pi fun t => continuous_apply _) isCompact_tensorSpectrum ?_ h ?_
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact comp_tensorMapLeft_mem_tensorSpectrum f hf hy
    · intro hx
      obtain ⟨y, hy, e⟩ := exists_comp_tensorMapLeft_eq hAm f hf hx
      exact ⟨y, hy, e⟩
  · intro x _
    refine Set.Subsingleton.isPreconnected ?_
    rintro y₁ ⟨h₁, e₁⟩ y₂ ⟨h₂, e₂⟩
    exact eq_of_comp_tensorMapLeft_eq f hd h₁ h₂
      ((Set.mem_singleton_iff.mp e₁).trans (Set.mem_singleton_iff.mp e₂).symm)

end Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumSimpleExtension
