import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.GeometricConnectedness
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {C N N' : Type u} [Field C] [NormedField N] [NormedField N'] [Algebra C N] [Algebra C N']

theorem spectralNorm_mul {x : N ⊗[C] N' → ℝ} (hx : x ∈ specPair C N N') (a b) : x (a * b) = x a * x b :=
  hx.1 a b

theorem spectralNorm_add {x : N ⊗[C] N' → ℝ} (hx : x ∈ specPair C N N') (a b) : x (a + b) ≤ max (x a) (x b) :=
  hx.2.1 a b

theorem spectralNorm_tmul {x : N ⊗[C] N' → ℝ} (hx : x ∈ specPair C N N') (a : N) (b : N') :
    x (a ⊗ₜ b) = ‖a‖ * ‖b‖ :=
  hx.2.2 a b

theorem spectralNorm_zero {x : N ⊗[C] N' → ℝ} (hx : x ∈ specPair C N N') : x 0 = 0 := by
  have h := spectralNorm_tmul hx 0 1
  rw [TensorProduct.zero_tmul] at h
  simpa using h

theorem spectralNorm_one {x : N ⊗[C] N' → ℝ} (hx : x ∈ specPair C N N') : x 1 = 1 := by
  have h := spectralNorm_tmul hx 1 1
  rw [Algebra.TensorProduct.one_def] at *
  simpa using h

theorem spectralNorm_neg {x : N ⊗[C] N' → ℝ} (hx : x ∈ specPair C N N') (t) : x (-t) = x t := by
  have h1 : x (-1) = 1 := by
    have h := spectralNorm_tmul hx (-1) 1
    rw [TensorProduct.neg_tmul, ← Algebra.TensorProduct.one_def] at h
    simpa using h
  rw [neg_eq_neg_one_mul, spectralNorm_mul hx, h1, one_mul]

theorem spectralNorm_nonneg {x : N ⊗[C] N' → ℝ} (hx : x ∈ specPair C N N') (t) : 0 ≤ x t := by
  have h := spectralNorm_add hx t (-t)
  rw [add_neg_cancel, spectralNorm_zero hx, spectralNorm_neg hx, max_self] at h
  exact h

theorem spectralNorm_sub_le {x : N ⊗[C] N' → ℝ} (hx : x ∈ specPair C N N') (s t) :
    x s ≤ max (x t) (x (s - t)) := by
  have h := spectralNorm_add hx t (s - t)
  rwa [add_sub_cancel] at h

theorem spectralNorm_le (t : N ⊗[C] N') : ∃ B : ℝ, ∀ x ∈ specPair C N N', x t ≤ B := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, fun x hx => (spectralNorm_zero hx).le⟩
  | tmul a b => exact ⟨‖a‖ * ‖b‖, fun x hx => (spectralNorm_tmul hx a b).le⟩
  | add s t hs ht =>
    obtain ⟨B1, h1⟩ := hs
    obtain ⟨B2, h2⟩ := ht
    exact ⟨max B1 B2, fun x hx => (spectralNorm_add hx s t).trans (max_le_max (h1 x hx) (h2 x hx))⟩

theorem isClosed_spectralNorm : IsClosed (specPair C N N') := by
  have e : specPair C N N' = (⋂ a, ⋂ b, {x : N ⊗[C] N' → ℝ | x (a * b) = x a * x b}) ∩
      ((⋂ a, ⋂ b, {x : N ⊗[C] N' → ℝ | x (a + b) ≤ max (x a) (x b)}) ∩
      ⋂ (a : N), ⋂ (b : N'), {x : N ⊗[C] N' → ℝ | x (a ⊗ₜ b) = ‖a‖ * ‖b‖}) := by
    ext x; simp [specPair]
  rw [e]
  refine IsClosed.inter (isClosed_iInter fun a => isClosed_iInter fun b => ?_)
    (IsClosed.inter (isClosed_iInter fun a => isClosed_iInter fun b => ?_)
      (isClosed_iInter fun a => isClosed_iInter fun b => ?_))
  · exact isClosed_eq (continuous_apply _) ((continuous_apply a).mul (continuous_apply b))
  · exact isClosed_le (continuous_apply _) ((continuous_apply a).max (continuous_apply b))
  · exact isClosed_eq (continuous_apply _) continuous_const

theorem isCompact_spectralNorm : IsCompact (specPair C N N') := by
  choose B hB using (spectralNorm_le (C := C) (N := N) (N' := N'))
  have hK : IsCompact (Set.pi Set.univ fun t => Set.Icc (0 : ℝ) (B t)) :=
    isCompact_univ_pi fun t => isCompact_Icc
  refine hK.of_isClosed_subset isClosed_spectralNorm ?_
  intro x hx
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
  exact fun t => ⟨spectralNorm_nonneg hx t, hB t x hx⟩

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness
