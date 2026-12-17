import Desingularization.LogResolution.AdditivePolynomials.PolydiscAutomorphismBaseMap
import Desingularization.LogResolution.AdditivePolynomials.InjectiveDeckDisplacement
import Desingularization.LogResolution.AdditivePolynomials.TranslatedSubstitutionUniqueness
import Desingularization.LogResolution.AdditivePolynomials.IsometricBaseChange
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations

universe u
namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero

section
variable {k K Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField Q] [Algebra k Q] {p n j : ℕ}
  {t : Fin n → K} (hj : j ≤ n)

lemma baseMap_congr {ι₁ ι₂ : K →ₐ[k] Q} (S₁ : TangentModelData p ι₁ t j) (S₂ : TangentModelData p ι₂ t j)
    (hΦ : ∀ (h₁ : S₁.M) (h₂ : S₂.M), (h₁ : K) = h₂ → S₁.Φ h₁ = S₂.Φ h₂) (m : Fin j) :
    baseMap S₁ hj m = baseMap S₂ hj m := by
  unfold baseMap
  rw [hΦ _ ⟨t (Fin.castLE hj m), S₂.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ rfl]

lemma tensorNorm_congr {ι₁ ι₂ : K →ₐ[k] Q} (S₁ : TangentModelData p ι₁ t j) (S₂ : TangentModelData p ι₂ t j) (hM : S₁.M = S₂.M)
    (hΦ : ∀ (h₁ : S₁.M) (h₂ : S₂.M), (h₁ : K) = h₂ → S₁.Φ h₁ = S₂.Φ h₂) {r : ℕ} (c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q)
    (h : Fin r → S₂.M) : tensorNorm S₂ hj c h = tensorNorm S₁ hj c (fun s => ⟨h s, by rw [hM]; exact (h s).2⟩) := by
  unfold tensorNorm
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hΦ _ _ rfl]

theorem isDeckTransformation_congr {ι₁ ι₂ : K →ₐ[k] Q} (S₁ : TangentModelData p ι₁ t j) (S₂ : TangentModelData p ι₂ t j) (hM : S₁.M = S₂.M)
    (hΦ : ∀ (h₁ : S₁.M) (h₂ : S₂.M), (h₁ : K) = h₂ → S₁.Φ h₁ = S₂.Φ h₂) (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) :
    IsDeckTransformation S₁ hj δ → IsDeckTransformation S₂ hj δ := by
  rintro ⟨h1, h2, h3⟩
  refine ⟨h1, fun m => ?_, fun r c h hc => ?_⟩
  · rw [← baseMap_congr hj S₁ S₂ hΦ m]
    exact h2 m
  · rw [tensorNorm_congr hj S₁ S₂ hM hΦ, tensorNorm_congr hj S₁ S₂ hM hΦ]
    exact h3 r c _ hc
end

section
variable {P Q : Type u} [NormedField P] [NormedField Q] {j : ℕ}

lemma displacement_map_of_isometry (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    displacement (fun m => map i (δ m)) = displacement δ := by
  unfold displacement
  congr 1
  funext m
  rw [show map i (δ m) - X m = map i (δ m - X m) by rw [map_sub, map_X], supNorm_map i hi]

lemma map_injective (i : P →+* Q) {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : map i f = map i g) : f = g := by
  ext I
  have := congrArg (coeff I) h
  rw [coeff_map, coeff_map] at this
  exact i.injective this
end
end Desingularization.LogResolution.AnalyticFrames.FiberAtZero
