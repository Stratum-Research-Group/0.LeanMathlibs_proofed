import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.InvariantDecomposition
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TorsorAction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {k K Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField Q] [IsUltrametricDist Q]
  [Algebra k Q] [CompleteSpace Q] {p n j : ℕ} {ι : K →ₐ[k] Q} {t : Fin n → K}

lemma comparison_comp_automorphism {τ σ : Fin j → series j Q} (hτ : IsAutomorphism τ) (hσ : IsAutomorphism σ) {f : series j Q} (hf : IsBounded f) :
    comparison τ (comparison σ f) = comparison (fun m => comparison τ (σ m)) f := by
  obtain ⟨ρ1, h01, h11, a1⟩ := isAdmissible_of_isAutomorphism hτ
  obtain ⟨ρ2, h02, h12, a2⟩ := isAdmissible_of_isAutomorphism hσ
  exact comp_comp (isAdmissible_mono a1 (le_max_left ρ1 ρ2)) (isAdmissible_mono a2 (le_max_right ρ1 ρ2))
    (le_trans h01 (le_max_left _ _)) (max_lt h11 h12) hf

lemma hasBoundedCoeffs_comparison_comp_automorphism {τ : Fin j → series j Q} (hτ : IsAutomorphism τ) {f : series j Q} (hf : IsBounded f) :
    IsBounded (comparison τ f) := by
  obtain ⟨ρ, h0, h1, a⟩ := isAdmissible_of_isAutomorphism hτ
  exact hasBoundedCoeffs_comp a h0 h1.le hf

lemma comparison_inv_cancel {τ σ : Fin j → series j Q} (hτ : IsAutomorphism τ) (hσ : IsAutomorphism σ) (hinv : ∀ m, comparison τ (σ m) = X m)
    {f : series j Q} (hf : IsBounded f) : comparison τ (comparison σ f) = f := by
  rw [comparison_comp_automorphism hτ hσ hf]
  simp only [hinv]
  exact comp_X_eq_self f

lemma hasBoundedCoeffs_twist (S : ChartPredatum p ι t j) (hj : j ≤ n) (m : Fin j) : IsBounded (beta S hj m) := by
  refine ⟨‖ι (t (Fin.castLE hj m))‖, fun J => ?_⟩
  unfold beta
  rw [coeff_changeOfVariables]
  exact S.vc.contr _ _

lemma isDeckTransformation_X (S : ChartPredatum p ι t j) (hj : j ≤ n) : IsDeckTransformation S hj (fun m => X m) := by
  refine ⟨⟨fun m => ⟨fun I => ?_, by simp⟩, by rw [jacobian_X]; simp⟩, fun m => comp_X_eq_self _,
    fun r c h _ => ?_⟩
  · rw [coeff_X]
    split_ifs <;> simp
  · simp only [comp_X_eq_self]

lemma isDeckTransformation_inv (S : ChartPredatum p ι t j) (hj : j ≤ n) {δ σ : Fin j → series j Q} (hδ : IsDeckTransformation S hj δ)
    (hσ : IsAutomorphism σ) (h1 : ∀ m, comparison δ (σ m) = X m) (h2 : ∀ m, comparison σ (δ m) = X m) :
    IsDeckTransformation S hj σ := by
  refine ⟨hσ, fun m => ?_, fun r c h hc => ?_⟩
  · conv_rhs => rw [← comparison_inv_cancel hσ hδ.1 h2 (hasBoundedCoeffs_twist S hj m)]
    rw [hδ.2.1 m]
  · have hb : ∀ s, IsBounded (comparison σ (c s)) := fun s => hasBoundedCoeffs_comparison_comp_automorphism hσ (hc s)
    have key := hδ.2.2 r (fun s => comparison σ (c s)) h hb
    simp only [comparison_inv_cancel hδ.1 hσ h1 (hc _)] at key
    exact key.symm

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TorsorAction
