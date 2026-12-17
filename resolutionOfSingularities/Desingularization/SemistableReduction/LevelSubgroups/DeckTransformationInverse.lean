import Desingularization.SemistableReduction.LevelSubgroups.SeriesEvaluationTransport
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.AdmissibleAutomorphismAction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField Q] [IsUltrametricDist Q]
  [Algebra k Q] [CompleteSpace Q] {p n j : ℕ} {ι : K →ₐ[k] Q} {t : Fin n → K}

lemma subst_subst_of_isAut {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ f) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ m)) f := by
  obtain ⟨ρ1, h01, h11, a1⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hτ
  obtain ⟨ρ2, h02, h12, a2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hσ
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le a1 (le_max_left ρ1 ρ2)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le a2 (le_max_right ρ1 ρ2))
    (le_trans h01 (le_max_left _ _)) (max_lt h11 h12) hf

lemma isBounded_subst_of_isAut {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) := by
  obtain ⟨ρ, h0, h1, a⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hτ
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp a h0 h1.le hf

lemma subst_subst_eq_self_of_inverse {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (hinv : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ m) = X m)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ f) = f := by
  rw [subst_subst_of_isAut hτ hσ hf]
  simp only [hinv]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self f

lemma isBounded_baseMap (S : PowerSeriesModel p ι t j) (hj : j ≤ n) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseMap S hj m) := by
  refine ⟨‖ι (t (Fin.castLE hj m))‖, fun J => ?_⟩
  unfold baseMap
  rw [coeff_fiberCoeff]
  exact S.vc.contr _ _

lemma isDeckTransformation_X (S : PowerSeriesModel p ι t j) (hj : j ≤ n) : IsDeckTransformation S hj (fun m => X m) := by
  refine ⟨⟨fun m => ⟨fun I => ?_, by simp⟩, by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_X]; simp⟩, fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self _, fun r c h _ => ?_⟩
  · rw [coeff_X]
    split_ifs <;> simp
  · simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]

lemma isDeckTransformation_of_inverse (S : PowerSeriesModel p ι t j) (hj : j ≤ n) {δ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hδ : IsDeckTransformation S hj δ)
    (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (h1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (σ m) = X m) (h2 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (δ m) = X m) :
    IsDeckTransformation S hj σ := by
  refine ⟨hσ, fun m => ?_, fun r c h hc => ?_⟩
  · conv_rhs => rw [← subst_subst_eq_self_of_inverse hσ hδ.1 h2 (isBounded_baseMap S hj m)]
    rw [hδ.2.1 m]
  · have hb : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (c s)) := fun s => isBounded_subst_of_isAut hσ (hc s)
    have := hδ.2.2 r (fun s => Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (c s)) h hb
    simp only [subst_subst_eq_self_of_inverse hδ.1 hσ h1 (hc _)] at this
    exact this.symm

end
end Desingularization.SemistableReduction.AnalyticFrames.AdmissibleAutomorphismAction
