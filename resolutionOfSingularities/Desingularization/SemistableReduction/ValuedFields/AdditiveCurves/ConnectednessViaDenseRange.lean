import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.NormedAlgebraHoms
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AmbientAlgebraicClosure
open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DiskConnectedness
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness

variable {C N N₂ N' : Type u} [NormedField C] [NormedField N] [NormedField N₂] [NormedField N']
  [IsUltrametricDist N] [IsUltrametricDist N₂] [IsUltrametricDist N']
  [NormedAlgebra C N] [NormedAlgebra C N₂] [NormedAlgebra C N']

theorem denseRange_approx (f : N →ₐ[C] N₂) (hd : ∀ l : N₂, ∀ ε : ℝ, 0 < ε → ∃ k : N, ‖l - f k‖ < ε)
    (z : N₂ ⊗[C] N') {ε : ℝ} (hε : 0 < ε) :
    ∃ z' : N ⊗[C] N', ∀ y ∈ specPair C N₂ N', y (z - restrictionLinear f z') ≤ ε := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, fun y hy => by simp [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness.spectralNorm_zero hy, hε.le]⟩
  | tmul l b =>
    by_cases hb : b = 0
    · exact ⟨0, fun y hy => by simp [hb, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness.spectralNorm_zero hy, hε.le]⟩
    have hbp : 0 < ‖b‖ := norm_pos_iff.mpr hb
    obtain ⟨k, hk⟩ := hd l (ε / ‖b‖) (div_pos hε hbp)
    refine ⟨k ⊗ₜ b, fun y hy => ?_⟩
    rw [show restrictionLinear f (k ⊗ₜ[C] b) = f k ⊗ₜ b by simp [restrictionLinear], ← TensorProduct.sub_tmul, spectralNorm_tmul hy]
    rw [lt_div_iff₀ hbp] at hk
    exact hk.le
  | add z w hz hw =>
    obtain ⟨z', hz'⟩ := hz
    obtain ⟨w', hw'⟩ := hw
    refine ⟨z' + w', fun y hy => ?_⟩
    rw [map_add, add_sub_add_comm]
    exact (spectralNorm_add hy _ _).trans (max_le (hz' y hy) (hw' y hy))

theorem residueField_map_injective (f : N →ₐ[C] N₂) (hd : ∀ l : N₂, ∀ ε : ℝ, 0 < ε → ∃ k : N, ‖l - f k‖ < ε)
    {y₁ y₂ : N₂ ⊗[C] N' → ℝ} (h₁ : y₁ ∈ specPair C N₂ N') (h₂ : y₂ ∈ specPair C N₂ N')
    (h : (fun t => y₁ (restrictionLinear f t)) = (fun t => y₂ (restrictionLinear f t))) : y₁ = y₂ := by
  funext z
  have key : ∀ ε : ℝ, 0 < ε → |y₁ z - y₂ z| ≤ 2 * ε := by
    intro ε hε
    obtain ⟨z', hz'⟩ := denseRange_approx f hd z hε
    have e : y₁ (restrictionLinear f z') = y₂ (restrictionLinear f z') := congrFun h z'
    have b1 : ∀ y ∈ specPair C N₂ N', |y z - y (restrictionLinear f z')| ≤ ε := by
      intro y hy
      have a1 := spectralNorm_sub_le hy z (restrictionLinear f z')
      have a2 := spectralNorm_sub_le hy (restrictionLinear f z') z
      rw [← neg_sub, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness.spectralNorm_neg hy] at a2
      have := hz' y hy
      rw [abs_le]; constructor
      · rcases le_max_iff.mp a2 with h | h <;> linarith [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness.spectralNorm_nonneg hy z]
      · rcases le_max_iff.mp a1 with h | h <;> linarith [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness.spectralNorm_nonneg hy (restrictionLinear f z')]
    have := b1 y₁ h₁
    have := b1 y₂ h₂
    rw [e] at *
    calc |y₁ z - y₂ z| = |(y₁ z - y₂ (restrictionLinear f z')) - (y₂ z - y₂ (restrictionLinear f z'))| := by ring_nf
      _ ≤ |y₁ z - y₂ (restrictionLinear f z')| + |y₂ z - y₂ (restrictionLinear f z')| := abs_sub _ _
      _ ≤ 2 * ε := by linarith
  by_contra hne
  have hp : 0 < |y₁ z - y₂ z| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have := key (|y₁ z - y₂ z| / 4) (by positivity)
  linarith

theorem isConnected_of_dense (hAm : amalgamation.{u}) (f : N →ₐ[C] N₂) (hf : ∀ a, ‖f a‖ = ‖a‖)
    (hd : ∀ l : N₂, ∀ ε : ℝ, 0 < ε → ∃ k : N, ‖l - f k‖ < ε) (h : _root_.IsConnected (specPair C N N')) :
    _root_.IsConnected (specPair C N₂ N') := by
  refine isConnected_of_fibers (f := fun (y : N₂ ⊗[C] N' → ℝ) t => y (restrictionLinear f t))
    (continuous_pi fun t => continuous_apply _) isCompact_spectralNorm ?_ h ?_
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact restrict_mem f hf hy
    · intro hx
      obtain ⟨y, hy, e⟩ := restrict_surjective hAm f hf hx
      exact ⟨y, hy, e⟩
  · intro x _
    refine Set.Subsingleton.isPreconnected ?_
    rintro y₁ ⟨h₁, e₁⟩ y₂ ⟨h₂, e₂⟩
    exact residueField_map_injective f hd h₁ h₂
      ((Set.mem_singleton_iff.mp e₁).trans (Set.mem_singleton_iff.mp e₂).symm)

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DiskConnectedness
