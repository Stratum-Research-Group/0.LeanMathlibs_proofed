import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.PhiInvariance
open scoped Topology
open Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GaussNormEstimates
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
  [CompleteSpace P] {K' N : Subfield P} {CC : Subring P} {D : ℕ → CC → CC} {φ₀ : CC →+* PowerSeries P}

lemma isometry_continuous (h : P ≃ₐ[k] P) (hh : ∀ z, ‖h z‖ = ‖z‖) : Continuous h :=
  AddMonoidHomClass.continuous_of_bound h 1 (fun z => by rw [hh, one_mul])

lemma isometry_eval (h : P ≃ₐ[k] P) (hh : ∀ z, ‖h z‖ = ‖z‖) {f : PowerSeries P} (hf : restriction f) {s : P}
    (hs : ‖s‖ ≤ 1) : h (eval f s) = ∑' m, h (PowerSeries.coeff m f) * h s ^ m := by
  have hsum := ((summable_eval hf hs).hasSum.map h (isometry_continuous h hh)).tsum_eq
  rw [eval, ← hsum]
  simp

lemma coeff_stabilizes (hφ : IsLift K' N CC D φ₀) (h : P ≃ₐ[k] P) (hh : ∀ z, ‖h z‖ = ‖z‖) {lam : P}
    (hlam0 : lam ≠ 0) (hlamN : lam ∈ N) {t₁ : P}
    (ht₁ : gaussNormOver k ((N : Set P) ∪ h '' (N : Set P)) t₁) {s : P} (hs : ‖s‖ ≤ 1)
    (hsd : h s = lam * t₁ / h lam) (x' : CC →+* P) {ρ : ℝ}
    (hρ : ∀ y : CC, ‖x' y - generatorX hφ t₁ ht₁.1.le y‖ ≤ ρ * ‖(y : P)‖) (y : CC)
    (hx'y : x' y = h (generatorX hφ s hs y)) (m : ℕ) :
    ‖h (lam⁻¹ ^ m * PowerSeries.coeff m (φ₀ y)) - lam⁻¹ ^ m * PowerSeries.coeff m (φ₀ y)‖ * ‖lam‖ ^ m
      ≤ ρ * ‖(y : P)‖ := by
  set a := fun m => PowerSeries.coeff m (φ₀ y)
  have hlam1 : ‖lam / h lam‖ = 1 := by
    rw [norm_div, hh]; exact div_self (norm_ne_zero_iff.2 hlam0)
  set F : PowerSeries P := PowerSeries.mk fun m => h (a m) * (lam / h lam) ^ m - a m
  have hFc : ∀ m, PowerSeries.coeff m F = h (a m) * (lam / h lam) ^ m - a m := fun m => by
    simp [F]
  have hFle : ∀ m, ‖PowerSeries.coeff m F‖ ≤ ‖a m‖ := fun m => by
    rw [hFc]; refine norm_sub_le_max ?_ le_rfl
    rw [norm_mul, norm_pow, hlam1, one_pow, mul_one, hh]
  have hFR : restriction F := squeeze_zero (fun _ => norm_nonneg _) hFle (restrict_of_lift hφ y)
  have hev : eval F t₁ = x' y - generatorX hφ t₁ ht₁.1.le y := by
    rw [hx'y, extension_apply, extension_apply, isometry_eval h hh (restrict_of_lift hφ y) hs, hsd, eval, eval,
      ← Summable.tsum_sub _ (summable_eval (restrict_of_lift hφ y) ht₁.1.le)]
    · congr 1; ext m; rw [hFc]
      have : h lam ≠ 0 := by rw [← norm_ne_zero_iff, hh]; exact norm_ne_zero_iff.2 hlam0
      field_simp
      ring
    · have hs2 := (summable_eval hFR ht₁.1.le).add (summable_eval (restrict_of_lift hφ y) ht₁.1.le)
      refine hs2.congr fun m => ?_
      rw [hFc]
      have : h lam ≠ 0 := by rw [← norm_ne_zero_iff, hh]; exact norm_ne_zero_iff.2 hlam0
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
  have key := coeff_le_eval ht₁ hFR hmem m
  rw [hev] at key
  refine le_trans (le_of_eq ?_) (key.trans (hρ y))
  rw [hFc]
  have : h lam ≠ 0 := by rw [← norm_ne_zero_iff, hh]; exact norm_ne_zero_iff.2 hlam0
  rw [map_mul, map_pow, map_inv₀, ← norm_pow, ← norm_mul]
  congr 1
  simp only [a]
  have hl : (1 / lam) ^ m * lam ^ m = 1 := by
    rw [one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hlam0)]
  linear_combination (-(PowerSeries.coeff m (φ₀ y))) * hl

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GaussNormEstimates
