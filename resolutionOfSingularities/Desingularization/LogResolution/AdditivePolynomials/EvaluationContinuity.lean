import Desingularization.LogResolution.AdditivePolynomials.PointAtPower
open scoped Topology
open Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GaussPointExtension
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
  [CompleteSpace P] {K' N : Subfield P} {CC : Subring P} {D : ℕ → CC → CC} {φ₀ : CC →+* PowerSeries P}

lemma continuous_of_norm_map_eq (h : P ≃ₐ[k] P) (hh : ∀ z, ‖h z‖ = ‖z‖) : Continuous h :=
  AddMonoidHomClass.continuous_of_bound h 1 (fun z => by rw [hh, one_mul])

lemma map_evalSeries_eq_tsum (h : P ≃ₐ[k] P) (hh : ∀ z, ‖h z‖ = ‖z‖) {f : PowerSeries P} (hf : CoeffTendstoZero f) {s : P}
    (hs : ‖s‖ ≤ 1) : h (evalSeries f s) = ∑' m, h (PowerSeries.coeff m f) * h s ^ m := by
  have := ((summable_coeff_mul_pow hf hs).hasSum.map h (continuous_of_norm_map_eq h hh)).tsum_eq
  rw [evalSeries, ← this]
  simp

lemma norm_map_coeff_sub_mul_pow_le (hφ : IsPowerSeriesLift K' N CC D φ₀) (h : P ≃ₐ[k] P) (hh : ∀ z, ‖h z‖ = ‖z‖) {lam : P}
    (hlam0 : lam ≠ 0) (hlamN : lam ∈ N) {t₁ : P}
    (ht₁ : IsGaussPointOver k ((N : Set P) ∪ h '' (N : Set P)) t₁) {s : P} (hs : ‖s‖ ≤ 1)
    (hsd : h s = lam * t₁ / h lam) (x' : CC →+* P) {ρ : ℝ}
    (hρ : ∀ y : CC, ‖x' y - pointAt hφ t₁ ht₁.1.le y‖ ≤ ρ * ‖(y : P)‖) (y : CC)
    (hx'y : x' y = h (pointAt hφ s hs y)) (m : ℕ) :
    ‖h (lam⁻¹ ^ m * PowerSeries.coeff m (φ₀ y)) - lam⁻¹ ^ m * PowerSeries.coeff m (φ₀ y)‖ * ‖lam‖ ^ m
      ≤ ρ * ‖(y : P)‖ := by
  set a := fun m => PowerSeries.coeff m (φ₀ y)
  have hhl : h lam ≠ 0 := by rw [← norm_ne_zero_iff, hh]; exact norm_ne_zero_iff.2 hlam0
  have hlam1 : ‖lam / h lam‖ = 1 := by
    rw [norm_div, hh]; exact div_self (norm_ne_zero_iff.2 hlam0)
  set F : PowerSeries P := PowerSeries.mk fun m => h (a m) * (lam / h lam) ^ m - a m
  have hFc : ∀ m, PowerSeries.coeff m F = h (a m) * (lam / h lam) ^ m - a m := fun m => by
    simp [F]
  have hFle : ∀ m, ‖PowerSeries.coeff m F‖ ≤ ‖a m‖ := fun m => by
    rw [hFc]; refine norm_sub_le_of_le ?_ le_rfl
    rw [norm_mul, norm_pow, hlam1, one_pow, mul_one, hh]
  have hFR : CoeffTendstoZero F := squeeze_zero (fun _ => norm_nonneg _) hFle (coeffTendstoZero_of_isPowerSeriesLift hφ y)
  have hev : evalSeries F t₁ = x' y - pointAt hφ t₁ ht₁.1.le y := by
    rw [hx'y, pointAt_apply, pointAt_apply, map_evalSeries_eq_tsum h hh (coeffTendstoZero_of_isPowerSeriesLift hφ y) hs, hsd, evalSeries, evalSeries,
      ← Summable.tsum_sub _ (summable_coeff_mul_pow (coeffTendstoZero_of_isPowerSeriesLift hφ y) ht₁.1.le)]
    · congr 1; ext m; rw [hFc]
      field_simp
      ring
    · have := (summable_coeff_mul_pow hFR ht₁.1.le).add (summable_coeff_mul_pow (coeffTendstoZero_of_isPowerSeriesLift hφ y) ht₁.1.le)
      refine this.congr fun m => ?_
      rw [hFc]
      field_simp
      ring
  have hmem : ∀ m, PowerSeries.coeff m F ∈ IntermediateField.adjoin k ((N : Set P) ∪ h '' (N : Set P)) := by
    intro m
    have haN : a m ∈ N := (((hφ.1 y).1).1 m).1
    have h1 : a m ∈ IntermediateField.adjoin k ((N : Set P) ∪ h '' (N : Set P)) :=
      IntermediateField.subset_adjoin k _ (Or.inl haN)
    have h2 : h (a m) ∈ IntermediateField.adjoin k ((N : Set P) ∪ h '' (N : Set P)) :=
      IntermediateField.subset_adjoin k _ (Or.inr ⟨_, haN, rfl⟩)
    have h3 : lam ∈ IntermediateField.adjoin k ((N : Set P) ∪ h '' (N : Set P)) :=
      IntermediateField.subset_adjoin k _ (Or.inl hlamN)
    have h4 : h lam ∈ IntermediateField.adjoin k ((N : Set P) ∪ h '' (N : Set P)) :=
      IntermediateField.subset_adjoin k _ (Or.inr ⟨_, hlamN, rfl⟩)
    rw [hFc]
    exact sub_mem (mul_mem h2 (pow_mem (div_mem h3 h4) _)) h1
  have key := norm_coeff_le_norm_evalSeries ht₁ hFR hmem m
  rw [hev] at key
  refine le_trans (le_of_eq ?_) (key.trans (hρ y))
  rw [hFc]
  rw [map_mul, map_pow, map_inv₀, ← norm_pow, ← norm_mul]
  congr 1
  simp only [a]
  have hl : (1 / lam) ^ m * lam ^ m = 1 := by
    rw [one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hlam0)]
  linear_combination (-(PowerSeries.coeff m (φ₀ y))) * hl

end
end Desingularization.LogResolution.AnalyticFrames.GaussPointExtension
