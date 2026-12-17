import Desingularization.LogResolution.UniformizationStates.EvalAtTmulOne
open Polynomial
open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

variable {C N N' : Type u} [NormedField C] [NormedField N] [NormedField N'] [NormedAlgebra C N]
  [NormedAlgebra C N'] (a : N) {x : N ⊗[C] N' → ℝ}

noncomputable def distToBaseField : ℝ := ⨅ c : C, ‖a - algebraMap C N c‖

theorem distToBaseField_nonneg : 0 ≤ distToBaseField (C := C) a := Real.iInf_nonneg fun _ => norm_nonneg _

theorem distToBaseField_le_norm_sub (c : C) : distToBaseField (C := C) a ≤ ‖a - algebraMap C N c‖ :=
  ciInf_le ⟨0, by rintro _ ⟨c, rfl⟩; exact norm_nonneg _⟩ c

theorem seminormOfRadius_map [IsAlgClosed C] (hx : x ∈ tensorSpectrum C N N') {r : ℝ} (hr : 0 ≤ r)
    (hρ : ∀ c : C, r ≤ ‖a - algebraMap C N c‖) (P : C[X]) :
    Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius (evalAtTmulOne (C := C) (N' := N') a) x r (P.map (algebraMap C N')) = ‖aeval a P‖ := by
  obtain ⟨hv, hv1⟩ := isMulUltrametricSeminorm_of_mem_tensorSpectrum hx
  refine eq_of_map_mul_of_eq_on_X_sub_C (fun P => Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius (evalAtTmulOne (C := C) (N' := N') a) x r (P.map (algebraMap C N')))
    (fun P => ‖aeval a P‖) (fun p q => by simp only [Polynomial.map_mul, Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius_mul hv hr])
    (fun p q => by simp only [map_mul, norm_mul]) (fun c => ?_) (fun c => ?_) P
  · simp only [map_C, Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius_C hv hr, apply_evalAtTmulOne_C a hx, aeval_C, norm_algebraMap']
  · rw [Polynomial.map_sub, map_X, map_C, Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius_X_sub_C hv hv1 hr, apply_evalAtTmulOne_X_sub_C a hx, map_sub, aeval_X,
      aeval_C]
    exact max_eq_left (hρ c)

theorem seminormOfRadius_distToBaseField_eq {y : N ⊗[C] N' → ℝ} (hx : x ∈ tensorSpectrum C N N') (hy : y ∈ tensorSpectrum C N N') (f : N'[X]) :
    Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius (evalAtTmulOne (C := C) (N' := N') a) x (distToBaseField (C := C) a) f = Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius (evalAtTmulOne (C := C) (N' := N') a) y (distToBaseField (C := C) a) f := by
  obtain ⟨hv, hv1⟩ := isMulUltrametricSeminorm_of_mem_tensorSpectrum hx
  obtain ⟨hw, hw1⟩ := isMulUltrametricSeminorm_of_mem_tensorSpectrum hy
  have hE : Set.EqOn (fun r => Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius (evalAtTmulOne (C := C) (N' := N') a) x r f)
      (fun r => Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius (evalAtTmulOne (C := C) (N' := N') a) y r f) (Set.Ioi (distToBaseField (C := C) a)) := by
    intro r hr
    have hr' : distToBaseField (C := C) a < r := hr
    obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt hr'
    have h0 : 0 ≤ r := (distToBaseField_nonneg a).trans hr'.le
    simp only
    rw [Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius_eq_gaussNorm_taylor hv hv1 h0 (algebraMap C N' c) (by rw [apply_evalAtTmulOne_X_sub_C a hx]; exact hc.le),
      Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius_eq_gaussNorm_taylor hw hw1 h0 (algebraMap C N' c) (by rw [apply_evalAtTmulOne_X_sub_C a hy]; exact hc.le)]
    congr 1
    funext b
    rw [apply_evalAtTmulOne_C a hx, apply_evalAtTmulOne_C a hy]
  have := hE.closure (Desingularization.NonarchimedeanAnalysis.DiscSeminorms.continuous_seminormOfRadius f) (Desingularization.NonarchimedeanAnalysis.DiscSeminorms.continuous_seminormOfRadius f)
  rw [closure_Ioi] at this
  exact this (Set.mem_Ici.mpr le_rfl)

end Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness
