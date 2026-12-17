import Desingularization.SemistableReduction.ImmediateRadicialExtensions.CompleteAlgClosedConnectedness

open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {C N N' : Type u} [Field C] [NormedField N] [NormedField N'] [Algebra C N] [Algebra C N']

theorem map_mul_of_mem_tensorSpectrum {x : N ⊗[C] N' → ℝ} (hx : x ∈ tensorSpectrum C N N') (a b) : x (a * b) = x a * x b := hx.1 a b

theorem map_add_le_of_mem_tensorSpectrum {x : N ⊗[C] N' → ℝ} (hx : x ∈ tensorSpectrum C N N') (a b) : x (a + b) ≤ max (x a) (x b) :=
  hx.2.1 a b

theorem apply_tmul_of_mem_tensorSpectrum {x : N ⊗[C] N' → ℝ} (hx : x ∈ tensorSpectrum C N N') (a : N) (b : N') :
    x (a ⊗ₜ b) = ‖a‖ * ‖b‖ := hx.2.2 a b

theorem map_zero_of_mem_tensorSpectrum {x : N ⊗[C] N' → ℝ} (hx : x ∈ tensorSpectrum C N N') : x 0 = 0 := by
  have h := apply_tmul_of_mem_tensorSpectrum hx 0 1
  rw [TensorProduct.zero_tmul] at h
  simpa using h

theorem map_one_of_mem_tensorSpectrum {x : N ⊗[C] N' → ℝ} (hx : x ∈ tensorSpectrum C N N') : x 1 = 1 := by
  have h := apply_tmul_of_mem_tensorSpectrum hx 1 1
  rw [Algebra.TensorProduct.one_def] at *
  simpa using h

theorem map_neg_of_mem_tensorSpectrum {x : N ⊗[C] N' → ℝ} (hx : x ∈ tensorSpectrum C N N') (t) : x (-t) = x t := by
  have h1 : x (-1) = 1 := by
    have h := apply_tmul_of_mem_tensorSpectrum hx (-1) 1
    rw [TensorProduct.neg_tmul, ← Algebra.TensorProduct.one_def] at h
    simpa using h
  rw [neg_eq_neg_one_mul, map_mul_of_mem_tensorSpectrum hx, h1, one_mul]

theorem apply_nonneg_of_mem_tensorSpectrum {x : N ⊗[C] N' → ℝ} (hx : x ∈ tensorSpectrum C N N') (t) : 0 ≤ x t := by
  have h := map_add_le_of_mem_tensorSpectrum hx t (-t)
  rw [add_neg_cancel, map_zero_of_mem_tensorSpectrum hx, map_neg_of_mem_tensorSpectrum hx, max_self] at h
  exact h

theorem apply_le_max_sub_of_mem_tensorSpectrum {x : N ⊗[C] N' → ℝ} (hx : x ∈ tensorSpectrum C N N') (s t) :
    x s ≤ max (x t) (x (s - t)) := by
  have h := map_add_le_of_mem_tensorSpectrum hx t (s - t)
  rwa [add_sub_cancel] at h

theorem exists_forall_mem_tensorSpectrum_apply_le (t : N ⊗[C] N') : ∃ B : ℝ, ∀ x ∈ tensorSpectrum C N N', x t ≤ B := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, fun x hx => (map_zero_of_mem_tensorSpectrum hx).le⟩
  | tmul a b => exact ⟨‖a‖ * ‖b‖, fun x hx => (apply_tmul_of_mem_tensorSpectrum hx a b).le⟩
  | add s t hs ht =>
    obtain ⟨B1, h1⟩ := hs
    obtain ⟨B2, h2⟩ := ht
    exact ⟨max B1 B2, fun x hx => (map_add_le_of_mem_tensorSpectrum hx s t).trans (max_le_max (h1 x hx) (h2 x hx))⟩

theorem isClosed_tensorSpectrum : IsClosed (tensorSpectrum C N N') := by
  have e : tensorSpectrum C N N' = (⋂ a, ⋂ b, {x : N ⊗[C] N' → ℝ | x (a * b) = x a * x b}) ∩
      ((⋂ a, ⋂ b, {x : N ⊗[C] N' → ℝ | x (a + b) ≤ max (x a) (x b)}) ∩
      ⋂ (a : N), ⋂ (b : N'), {x : N ⊗[C] N' → ℝ | x (a ⊗ₜ b) = ‖a‖ * ‖b‖}) := by
    ext x; simp [tensorSpectrum]
  rw [e]
  refine IsClosed.inter (isClosed_iInter fun a => isClosed_iInter fun b => ?_)
    (IsClosed.inter (isClosed_iInter fun a => isClosed_iInter fun b => ?_)
      (isClosed_iInter fun a => isClosed_iInter fun b => ?_))
  · exact isClosed_eq (continuous_apply _) ((continuous_apply a).mul (continuous_apply b))
  · exact isClosed_le (continuous_apply _) ((continuous_apply a).max (continuous_apply b))
  · exact isClosed_eq (continuous_apply _) continuous_const

theorem isCompact_tensorSpectrum : IsCompact (tensorSpectrum C N N') := by
  choose B hB using (exists_forall_mem_tensorSpectrum_apply_le (C := C) (N := N) (N' := N'))
  have hK : IsCompact (Set.pi Set.univ fun t => Set.Icc (0 : ℝ) (B t)) :=
    isCompact_univ_pi fun t => isCompact_Icc
  refine hK.of_isClosed_subset isClosed_tensorSpectrum ?_
  intro x hx
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
  exact fun t => ⟨apply_nonneg_of_mem_tensorSpectrum hx t, hB t x hx⟩

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
