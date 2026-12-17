import Desingularization.LogResolution.IsometricExtensions.PolydiscAutomorphismNearIdentity
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

noncomputable def conjugate (τ σ D : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q :=
  fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun a => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D a)) (σ m)

theorem conjugate_comp_eq_and_supNorm_sub_X_le {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hτ0 : ∀ m, constantCoeff (τ m) = 0)
    (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (hσ0 : ∀ m, constantCoeff (σ m) = 0) (hστ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (τ m) = X m)
    (hτσ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ m) = X m) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {D : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q}
    (hDb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (D m - X m)) (hDd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (D m - X m) ≤ ρ) :
    (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (conjugate τ σ D) (τ m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D m)) ∧ (∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (conjugate τ σ D m - X m)) ∧
      (∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (conjugate τ σ D m - X m) ≤ ρ) ∧
      ∀ F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F → Desingularization.NonarchimedeanAnalysis.Polydisc.comp D F = F → Desingularization.NonarchimedeanAnalysis.Polydisc.comp (conjugate τ σ D) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ F) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ F := by
  have hAτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ := isAdmissibleSubst_of_isPolydiscAutomorphism hτ hτ0 hρ0
  have hAσ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ σ := isAdmissibleSubst_of_isPolydiscAutomorphism hσ hσ0 hρ0
  have hAD : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ D := (isPolydiscAutomorphism_of_supNorm_sub_X_le hρ1 hDb hDd).2
  have hAA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (fun a => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D a)) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_comp hAτ hAD hρ0 hρ1.le
  have h1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (conjugate τ σ D) (τ m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D m) := fun m => by
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hAA hAσ hρ0 hρ1 (hasBoundedCoeffs_of_hasIntegralCoeffs (hτ.1 m).1)
    rw [hστ m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X] at this
    exact this.symm
  have hdiff : ∀ a, Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D a) - τ a) ≤ ρ := fun a => by
    have e : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D a) - τ a = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D a - X a) := by
      rw [comp_sub hAτ hρ0 hρ1 (hAD.hasBoundedCoeffs a) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]
    rw [e]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hAτ hρ0 hρ1.le (hDb a)).trans (hDd a)
  have h3 : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (conjugate τ σ D m - X m) ≤ ρ := fun m => by
    have e : conjugate τ σ D m - X m = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun a => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D a)) (σ m) - Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ m) := by
      rw [hτσ m]; rfl
    rw [e]
    exact (supNorm_comp_sub_comp_le hAA hAτ hρ0 hρ1 hρ0 hdiff (hasBoundedCoeffs_of_hasIntegralCoeffs (hσ.1 m).1)).trans
      (by nlinarith [supNorm_le_one_of_hasIntegralCoeffs (hσ.1 m).1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (σ m)])
  have h2 : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (conjugate τ σ D m - X m) := fun m =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hAA hρ0 hρ1.le (hasBoundedCoeffs_of_hasIntegralCoeffs (hσ.1 m).1)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)
  refine ⟨h1, h2, h3, fun F hF hDF => ?_⟩
  have hAγ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (conjugate τ σ D) := (isPolydiscAutomorphism_of_supNorm_sub_X_le hρ1 h2 h3).2
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hAγ hAτ hρ0 hρ1 hF]
  have : (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (conjugate τ σ D) (τ m)) = fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D m) := funext h1
  rw [this, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hAτ hAD hρ0 hρ1 hF, hDF]

lemma eq_of_comp_eq_comp {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} {ρ : ℝ} (hAτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hAσ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ σ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hστ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (τ m) = X m) {F F' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (hF' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F')
    (h : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ F = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ F') : F = F' := by
  have e : ∀ G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G → Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ G) = G := fun G hG => by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hAσ hAτ hρ0 hρ1 hG, funext hστ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]
  rw [← e F hF, h, e F' hF']

end

end Desingularization.LogResolution.FiberSystems.DeckSetTranslation
