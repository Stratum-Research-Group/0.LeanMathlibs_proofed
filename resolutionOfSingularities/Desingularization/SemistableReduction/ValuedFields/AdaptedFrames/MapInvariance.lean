import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.RecenteringExistence
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.WeightedNormTransfer
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.RecenteringJacobian
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.CommonExtension
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator

section
variable {k K Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField Q] [Algebra k Q] {p n j : ℕ}
  {t : Fin n → K} (hj : j ≤ n)

lemma invariant_congr {ι₁ ι₂ : K →ₐ[k] Q} (S₁ : ChartPredatum p ι₁ t j) (S₂ : ChartPredatum p ι₂ t j)
    (hΦ : ∀ (h₁ : S₁.M) (h₂ : S₂.M), (h₁ : K) = h₂ → S₁.Φ h₁ = S₂.Φ h₂) (m : Fin j) :
    beta S₁ hj m = beta S₂ hj m := by
  unfold beta
  rw [hΦ _ ⟨t (Fin.castLE hj m), S₂.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ rfl]

lemma weightedNorm_congr {ι₁ ι₂ : K →ₐ[k] Q} (S₁ : ChartPredatum p ι₁ t j) (S₂ : ChartPredatum p ι₂ t j) (hM : S₁.M = S₂.M)
    (hΦ : ∀ (h₁ : S₁.M) (h₂ : S₂.M), (h₁ : K) = h₂ → S₁.Φ h₁ = S₂.Φ h₂) {r : ℕ} (c : Fin r → series j Q)
    (h : Fin r → S₂.M) : chartWeight S₂ hj c h = chartWeight S₁ hj c (fun s => ⟨h s, by rw [hM]; exact (h s).2⟩) := by
  unfold chartWeight
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hΦ _ _ rfl]

theorem isDeckTransformation_congr {ι₁ ι₂ : K →ₐ[k] Q} (S₁ : ChartPredatum p ι₁ t j) (S₂ : ChartPredatum p ι₂ t j) (hM : S₁.M = S₂.M)
    (hΦ : ∀ (h₁ : S₁.M) (h₂ : S₂.M), (h₁ : K) = h₂ → S₁.Φ h₁ = S₂.Φ h₂) (δ : Fin j → series j Q) :
    IsDeckTransformation S₁ hj δ → IsDeckTransformation S₂ hj δ := by
  rintro ⟨h1, h2, h3⟩
  refine ⟨h1, fun m => ?_, fun r c h hc => ?_⟩
  · rw [← invariant_congr hj S₁ S₂ hΦ m]
    exact h2 m
  · rw [weightedNorm_congr hj S₁ S₂ hM hΦ, weightedNorm_congr hj S₁ S₂ hM hΦ]
    exact h3 r c _ hc
end

section
variable {P Q : Type u} [NormedField P] [NormedField Q] {j : ℕ}

lemma weightedSupNorm_map (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) (δ : Fin j → series j P) :
    Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm (fun m => map i (δ m)) = Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ := by
  unfold Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm
  congr 1
  funext m
  rw [show map i (δ m) - X m = map i (δ m - X m) by rw [map_sub, map_X], supNorm_map i hi]

lemma map_injective_powerSeries (i : P →+* Q) {f g : series j P} (h : map i f = map i g) : f = g := by
  ext I
  have := congrArg (coeff I) h
  rw [coeff_map, coeff_map] at this
  exact i.injective this
end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator
