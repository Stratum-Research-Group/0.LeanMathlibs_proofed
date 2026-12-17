import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.AutomorphismOfSmallDisplacement
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

noncomputable def conjugate (τ σ D : Fin j → series j Q) : Fin j → series j Q :=
  fun m => comparison (fun a => comparison τ (D a)) (σ m)

theorem conj_deckTransformation {τ σ : Fin j → series j Q} (hτ : IsAutomorphism τ) (hτ0 : ∀ m, constantCoeff (τ m) = 0)
    (hσ : IsAutomorphism σ) (hσ0 : ∀ m, constantCoeff (σ m) = 0) (hστ : ∀ m, comparison σ (τ m) = X m)
    (hτσ : ∀ m, comparison τ (σ m) = X m) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {D : Fin j → series j Q}
    (hDb : ∀ m, IsBounded (D m - X m)) (hDd : ∀ m, supNorm (D m - X m) ≤ ρ) :
    (∀ m, comparison (conjugate τ σ D) (τ m) = comparison τ (D m)) ∧ (∀ m, IsBounded (conjugate τ σ D m - X m)) ∧
      (∀ m, supNorm (conjugate τ σ D m - X m) ≤ ρ) ∧
      ∀ F : series j Q, IsBounded F → comparison D F = F → comparison (conjugate τ σ D) (comparison τ F) = comparison τ F := by
  have hAτ : IsAdmissible ρ τ := isAdmissible_of_isAutomorphism hτ hτ0 hρ0
  have hAσ : IsAdmissible ρ σ := isAdmissible_of_isAutomorphism hσ hσ0 hρ0
  have hAD : IsAdmissible ρ D := (isAutomorphism_of_displacement hρ1 hDb hDd).2
  have hAA : IsAdmissible ρ (fun a => comparison τ (D a)) := isAdmissible_comp hAτ hAD hρ0 hρ1.le
  have h1 : ∀ m, comparison (conjugate τ σ D) (τ m) = comparison τ (D m) := fun m => by
    have := comp_comp hAA hAσ hρ0 hρ1 (isBounded_of_isIntegral (hτ.1 m).1)
    rw [hστ m, comp_X] at this
    exact this.symm
  have hdiff : ∀ a, supNorm (comparison τ (D a) - τ a) ≤ ρ := fun a => by
    have e : comparison τ (D a) - τ a = comparison τ (D a - X a) := by
      rw [comp_sub hAτ hρ0 hρ1 (hAD.isBounded a) (hasBoundedCoeffs_X a), comp_X]
    rw [e]
    exact (supNorm_comp_le hAτ hρ0 hρ1.le (hDb a)).trans (hDd a)
  have h3 : ∀ m, supNorm (conjugate τ σ D m - X m) ≤ ρ := fun m => by
    have e : conjugate τ σ D m - X m = comparison (fun a => comparison τ (D a)) (σ m) - comparison τ (σ m) := by
      rw [hτσ m]; rfl
    rw [e]
    exact (supNorm_comp_sub_le hAA hAτ hρ0 hρ1 hρ0 hdiff (isBounded_of_isIntegral (hσ.1 m).1)).trans
      (by nlinarith [supNorm_le_one_of_isIntegral (hσ.1 m).1, supNorm_nonneg (σ m)])
  have h2 : ∀ m, IsBounded (conjugate τ σ D m - X m) := fun m =>
    hasBoundedCoeffs_sub (hasBoundedCoeffs_comp hAA hρ0 hρ1.le (isBounded_of_isIntegral (hσ.1 m).1)) (hasBoundedCoeffs_X m)
  refine ⟨h1, h2, h3, fun F hF hDF => ?_⟩
  have hAγ : IsAdmissible ρ (conjugate τ σ D) := (isAutomorphism_of_displacement hρ1 h2 h3).2
  rw [comp_comp hAγ hAτ hρ0 hρ1 hF]
  have : (fun m => comparison (conjugate τ σ D) (τ m)) = fun m => comparison τ (D m) := funext h1
  rw [this, ← comp_comp hAτ hAD hρ0 hρ1 hF, hDF]

lemma comp_injective {τ σ : Fin j → series j Q} {ρ : ℝ} (hAτ : IsAdmissible ρ τ) (hAσ : IsAdmissible ρ σ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hστ : ∀ m, comparison σ (τ m) = X m) {F F' : series j Q} (hF : IsBounded F) (hF' : IsBounded F')
    (h : comparison τ F = comparison τ F') : F = F' := by
  have e : ∀ G : series j Q, IsBounded G → comparison σ (comparison τ G) = G := fun G hG => by
    rw [comp_comp hAσ hAτ hρ0 hρ1 hG, funext hστ, comp_X_eq_self]
  rw [← e F hF, h, e F' hF']

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
