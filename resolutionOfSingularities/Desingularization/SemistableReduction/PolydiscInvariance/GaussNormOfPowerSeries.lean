import Desingularization.SemistableReduction.PolydiscInvariance.WeightedBounds
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.FamiliesPreservePushedValuation
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

noncomputable def gaussNormTerm (w : Desingularization.LogRegularModels.SeminormPoint k K) (ρ : σ → ℝ) (F : MvPowerSeries σ K) (d : σ →₀ ℕ) : ℝ := w.v (coeff d F) * radiusPow ρ d

noncomputable def gaussNorm (w : Desingularization.LogRegularModels.SeminormPoint k K) (ρ : σ → ℝ) (F : MvPowerSeries σ K) : ℝ := ⨆ d, gaussNormTerm w ρ F d

lemma radiusPow_nonneg {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (d : σ →₀ ℕ) : 0 ≤ radiusPow ρ d := by
  unfold radiusPow
  exact Finset.prod_nonneg fun i _ => pow_nonneg (hρ i) _

lemma radiusPow_zero (ρ : σ → ℝ) : radiusPow ρ 0 = 1 := by simp [radiusPow]

lemma gaussNormTerm_nonneg {w : Desingularization.LogRegularModels.SeminormPoint k K} {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    0 ≤ gaussNormTerm w ρ F d := mul_nonneg (w.nonneg _) (radiusPow_nonneg hρ d)

lemma toFun_zero (w : Desingularization.LogRegularModels.SeminormPoint k K) : w.v 0 = 0 := by
  have := w.supp 0 (Subalgebra.zero_mem _)
  exact this.2 (fun h => h.2.1 rfl)

lemma gaussNorm_le_of_isBoundedOnPolydisc {w : Desingularization.LogRegularModels.SeminormPoint k K} {ρ : σ → ℝ} {F : MvPowerSeries σ K} {t : ℝ} (h : IsBoundedOnPolydisc w ρ F t) : gaussNorm w ρ F ≤ t :=
  ciSup_le h.2

lemma bddAbove_range_gaussNormTerm {w : Desingularization.LogRegularModels.SeminormPoint k K} {ρ : σ → ℝ} {F : MvPowerSeries σ K} {t : ℝ} (h : IsBoundedOnPolydisc w ρ F t) :
    BddAbove (Set.range (gaussNormTerm w ρ F)) := ⟨t, by rintro _ ⟨d, rfl⟩; exact h.2 d⟩

lemma gaussNormTerm_le_gaussNorm {w : Desingularization.LogRegularModels.SeminormPoint k K} {ρ : σ → ℝ} {F : MvPowerSeries σ K} (hb : BddAbove (Set.range (gaussNormTerm w ρ F))) (d : σ →₀ ℕ) :
    gaussNormTerm w ρ F d ≤ gaussNorm w ρ F := le_ciSup hb d

lemma isBoundedOnPolydisc_gaussNorm {w : Desingularization.LogRegularModels.SeminormPoint k K} {ρ : σ → ℝ} {F : MvPowerSeries σ K} {t : ℝ} (h : IsBoundedOnPolydisc w ρ F t) : IsBoundedOnPolydisc w ρ F (gaussNorm w ρ F) :=
  ⟨h.1, fun d => gaussNormTerm_le_gaussNorm (bddAbove_range_gaussNormTerm h) d⟩

lemma gaussNorm_nonneg {w : Desingularization.LogRegularModels.SeminormPoint k K} {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) {F : MvPowerSeries σ K} {t : ℝ} (h : IsBoundedOnPolydisc w ρ F t) :
    0 ≤ gaussNorm w ρ F := le_trans (gaussNormTerm_nonneg hρ F 0) (gaussNormTerm_le_gaussNorm (bddAbove_range_gaussNormTerm h) 0)

lemma iSup_mul_iSup_le {f g : (σ →₀ ℕ) → ℝ} (hf : ∀ d, 0 ≤ f d) (hg : ∀ d, 0 ≤ g d) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ d e, f d * g e ≤ t) : (⨆ d, f d) * (⨆ e, g e) ≤ t := by
  rcases (Real.iSup_nonneg hg).lt_or_eq with hG | hG
  · rw [← le_div_iff₀ hG]
    refine ciSup_le fun d => ?_
    rw [le_div_iff₀ hG]
    rcases (hf d).lt_or_eq with hd | hd
    · rw [mul_comm, ← le_div_iff₀ hd]
      exact ciSup_le fun e => by rw [le_div_iff₀ hd, mul_comm]; exact h d e
    · rw [← hd, zero_mul]
      exact ht
  · rw [← hG, mul_zero]
    exact ht

lemma gaussNorm_mul (hWeightedBoundProperties : WeightedBoundProperties k) [Finite σ] {w : Desingularization.LogRegularModels.SeminormPoint k K} {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) {F G : MvPowerSeries σ K} {s s' : ℝ}
    (hF : IsBoundedOnPolydisc w ρ F s) (hG : IsBoundedOnPolydisc w ρ G s') : gaussNorm w ρ (F * G) = gaussNorm w ρ F * gaussNorm w ρ G := by
  have h1 := hWeightedBoundProperties.mul hρ (isBoundedOnPolydisc_gaussNorm hF) (isBoundedOnPolydisc_gaussNorm hG)
  refine le_antisymm (gaussNorm_le_of_isBoundedOnPolydisc h1) ?_
  have h2 := hWeightedBoundProperties.cancel hρ (isBoundedOnPolydisc_gaussNorm hF) (isBoundedOnPolydisc_gaussNorm hG) (isBoundedOnPolydisc_gaussNorm h1)
  exact iSup_mul_iSup_le (gaussNormTerm_nonneg hρ F) (gaussNormTerm_nonneg hρ G) (gaussNorm_nonneg hρ h1) h2

lemma gaussNorm_add_le (hWeightedBoundProperties : WeightedBoundProperties k) {w : Desingularization.LogRegularModels.SeminormPoint k K} {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) {F G : MvPowerSeries σ K} {s s' : ℝ}
    (hF : IsBoundedOnPolydisc w ρ F s) (hG : IsBoundedOnPolydisc w ρ G s') : gaussNorm w ρ (F + G) ≤ max (gaussNorm w ρ F) (gaussNorm w ρ G) := by
  have a := hWeightedBoundProperties.mono (isBoundedOnPolydisc_gaussNorm hF) (fun i => ⟨hρ i, le_rfl⟩) (le_max_left (gaussNorm w ρ F) (gaussNorm w ρ G))
  have b := hWeightedBoundProperties.mono (isBoundedOnPolydisc_gaussNorm hG) (fun i => ⟨hρ i, le_rfl⟩) (le_max_right (gaussNorm w ρ F) (gaussNorm w ρ G))
  exact gaussNorm_le_of_isBoundedOnPolydisc (hWeightedBoundProperties.add hρ a b).1

lemma gaussNorm_eq_gaussNormTerm_of_forall_le {w : Desingularization.LogRegularModels.SeminormPoint k K} {ρ : σ → ℝ} {F : MvPowerSeries σ K} {d₀ : σ →₀ ℕ} (h : ∀ d, gaussNormTerm w ρ F d ≤ gaussNormTerm w ρ F d₀) :
    gaussNorm w ρ F = gaussNormTerm w ρ F d₀ :=
  le_antisymm (ciSup_le h) (le_ciSup ⟨_, by rintro _ ⟨d, rfl⟩; exact h d⟩ d₀)

end Desingularization.SemistableReduction.CubeTranslations.FamiliesPreservePushedValuation
