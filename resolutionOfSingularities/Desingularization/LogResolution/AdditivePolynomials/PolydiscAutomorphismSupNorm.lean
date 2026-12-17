import Desingularization.LogResolution.AdditivePolynomials.FiberAtZero
import Desingularization.LogResolution.AdditivePolynomials.BestApproximation
open scoped NNReal
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma isAdmissibleSubst_zero_of_isPolydiscAutomorphism {c : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hc : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism c) (hc0 : ∀ m, constantCoeff (c m) = 0) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 c :=
  fun m => ⟨(hc.1 m).1, by rw [hc0, norm_zero]⟩

theorem supNorm_subst_of_isPolydiscAutomorphism {c : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hc : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism c) (hc0 : ∀ m, constantCoeff (c m) = 0)
    {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) : Desingularization.NonarchimedeanAnalysis.supNorm (subst c F) = Desingularization.NonarchimedeanAnalysis.supNorm F := by
  have hA := isAdmissibleSubst_zero_of_isPolydiscAutomorphism hc hc0
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hc0]
  obtain ⟨G, hG, _, hGc⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_inverse_of_constantCoeff_eq_zero (fun m => (hc.1 m).1) hc0
    (by rw [← ContractiveFiniteSums.constantCoeff_jacobian]; exact hc.2)
  apply le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hA le_rfl zero_le_one hF)
  have e : Desingularization.NonarchimedeanAnalysis.Polydisc.comp G (Desingularization.NonarchimedeanAnalysis.Polydisc.comp c F) = F := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hG hA le_rfl zero_lt_one hF]
    simp_rw [hGc]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self F
  calc Desingularization.NonarchimedeanAnalysis.supNorm F = Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp G (Desingularization.NonarchimedeanAnalysis.Polydisc.comp c F)) := by rw [e]
    _ ≤ _ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hG le_rfl zero_le_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA le_rfl zero_le_one hF)
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]

lemma norm_coeff_expansion_le {η : K →ₐ[k] P} {M B₀ : IntermediateField k K} {m : ℕ} (H : PolydiscHull η M B₀ m)
    (h : M) (I : Fin m →₀ ℕ) : ‖coeff I (H.ex h)‖ ≤ ‖η h‖ := by
  by_cases hI : I = 0
  · subst hI
    rw [coeff_zero_eq_constantCoeff_apply, H.const]
  by_cases hh : h = 0
  · subst hh
    simp
  exact (H.cls h hh I hI).le

lemma hasBoundedCoeffs_expansion {η : K →ₐ[k] P} {M B₀ : IntermediateField k K} {m : ℕ} (H : PolydiscHull η M B₀ m) (h : M) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (H.ex h) := ⟨_, norm_coeff_expansion_le H h⟩
end
end Desingularization.LogResolution.AnalyticFrames.FiberAtZero
