import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.FiberExpansion
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.OrthogonalBestApproximation
open scoped NNReal
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma isAdmissible_zero {c : Fin j → series j P} (hc : IsAutomorphism c) (hc0 : ∀ m, constantCoeff (c m) = 0) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.IsAdmissible 0 c :=
  fun m => ⟨(hc.1 m).1, by rw [hc0, norm_zero]⟩

theorem supNorm_subst_automorphism {c : Fin j → series j P} (hc : IsAutomorphism c) (hc0 : ∀ m, constantCoeff (c m) = 0)
    {F : series j P} (hF : IsBounded F) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (subst c F) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm F := by
  have hA := isAdmissible_zero hc hc0
  rw [← Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.comp_eq_subst hc0]
  obtain ⟨G, hG, _, hGc⟩ := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.inv_zero (fun m => (hc.1 m).1) hc0
    (by rw [← BestApproximation.constantCoeff_jacobian]; exact hc.2)
  apply le_antisymm (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.supNorm_comp_le hA le_rfl zero_le_one hF)
  have e : GlobalFrames.comparison G (GlobalFrames.comparison c F) = F := by
    rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.comp_comp hG hA le_rfl zero_lt_one hF]
    simp_rw [hGc]
    exact Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.comp_X_eq_self F
  calc Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm F = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (GlobalFrames.comparison G (GlobalFrames.comparison c F)) := by rw [e]
    _ ≤ _ := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.supNorm_comp_le hG le_rfl zero_le_one (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.hasBoundedCoeffs_comp hA le_rfl zero_le_one hF)
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]

lemma norm_coeff_hull_le {η : K →ₐ[k] P} {M B₀ : IntermediateField k K} {m : ℕ} (H : NormalHull η M B₀ m)
    (h : M) (I : Fin m →₀ ℕ) : ‖coeff I (H.ex h)‖ ≤ ‖η h‖ := by
  by_cases hI : I = 0
  · subst hI
    rw [coeff_zero_eq_constantCoeff_apply, H.const]
  by_cases hh : h = 0
  · subst hh
    simp
  exact (H.cls h hh I hI).le

lemma hasBoundedCoeffs_hull {η : K →ₐ[k] P} {M B₀ : IntermediateField k K} {m : ℕ} (H : NormalHull η M B₀ m) (h : M) :
    IsBounded (H.ex h) := ⟨_, norm_coeff_hull_le H h⟩
end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator
