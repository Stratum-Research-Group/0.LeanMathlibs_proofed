import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.DiskEmbedding
open Polynomial
open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DiskConnectedness

variable {C N N' : Type u} [NormedField C] [NormedField N] [NormedField N'] [NormedAlgebra C N]
  [NormedAlgebra C N'] (a : N) {x : N ⊗[C] N' → ℝ}

noncomputable def restrictionMap : ℝ := ⨅ c : C, ‖a - algebraMap C N c‖

theorem radius_nonneg : 0 ≤ restrictionMap (C := C) a := Real.iInf_nonneg fun _ => norm_nonneg _

theorem radius_le (c : C) : restrictionMap (C := C) a ≤ ‖a - algebraMap C N c‖ :=
  ciInf_le ⟨0, by rintro _ ⟨c, rfl⟩; exact norm_nonneg _⟩ c

theorem diskNorm_map [IsAlgClosed C] (hx : x ∈ specPair C N N') {r : ℝ} (hr : 0 ≤ r)
    (hρ : ∀ c : C, r ≤ ‖a - algebraMap C N c‖) (P : C[X]) :
    group (inclusion (C := C) (N' := N') a) x r (P.map (algebraMap C N')) = ‖aeval a P‖ := by
  obtain ⟨hv, hv1⟩ := isSeminorm_of_mem hx
  refine eq_of_mul_eq (fun P => group (inclusion (C := C) (N' := N') a) x r (P.map (algebraMap C N')))
    (fun P => ‖aeval a P‖) (fun p q => by simp only [Polynomial.map_mul, diskNorm_mul hv hr])
    (fun p q => by simp only [map_mul, norm_mul]) (fun c => ?_) (fun c => ?_) P
  · simp only [map_C, diskNorm_C hv hr, eval_embedding_C a hx, aeval_C, norm_algebraMap']
  · rw [Polynomial.map_sub, map_X, map_C, diskNorm_X_sub hv hv1 hr, eval_embedding_X_sub a hx, map_sub, aeval_X,
      aeval_C]
    exact max_eq_left (hρ c)

theorem diskNorm_radius_eq {y : N ⊗[C] N' → ℝ} (hx : x ∈ specPair C N N') (hy : y ∈ specPair C N N') (f : N'[X]) :
    group (inclusion (C := C) (N' := N') a) x (restrictionMap (C := C) a) f = group (inclusion (C := C) (N' := N') a) y (restrictionMap (C := C) a) f := by
  obtain ⟨hv, hv1⟩ := isSeminorm_of_mem hx
  obtain ⟨hw, hw1⟩ := isSeminorm_of_mem hy
  have hE : Set.EqOn (fun r => group (inclusion (C := C) (N' := N') a) x r f)
      (fun r => group (inclusion (C := C) (N' := N') a) y r f) (Set.Ioi (restrictionMap (C := C) a)) := by
    intro r hr
    have hr' : restrictionMap (C := C) a < r := hr
    obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt hr'
    have h0 : 0 ≤ r := (radius_nonneg a).trans hr'.le
    simp only
    rw [diskNorm_eq_gaussNorm hv hv1 h0 (algebraMap C N' c) (by rw [eval_embedding_X_sub a hx]; exact hc.le),
      diskNorm_eq_gaussNorm hw hw1 h0 (algebraMap C N' c) (by rw [eval_embedding_X_sub a hy]; exact hc.le)]
    congr 1
    funext b
    rw [eval_embedding_C a hx, eval_embedding_C a hy]
  have := hE.closure (continuous_diskNorm f) (continuous_diskNorm f)
  rw [closure_Ioi] at this
  exact this (Set.mem_Ici.mpr le_rfl)

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DiskConnectedness
