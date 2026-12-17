import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.LimitOfIterates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBallInvariantUnderSmallPolydisc
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {Ω : Type u} [Field Ω] [Algebra k Ω] {σ : Type}

theorem PointValuation.toFun_zero (w : SeminormPoint vk Ω) : w.v 0 = 0 := by
  by_cases h : (0 : Ω) ∈ w.R
  · exact (w.supp 0 h).2 (fun hu => hu.2.1 rfl)
  · exact w.junk 0 h

theorem PointValuation.toFun_inv (w : SeminormPoint vk Ω) (hR : w.R = ⊤) {c : Ω} (hc : c ≠ 0) : w.v c⁻¹ = (w.v c)⁻¹ := by
  have h1 := w.mul c (by simp [hR]) c⁻¹ (by simp [hR])
  rw [mul_inv_cancel₀ hc, w.one] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

theorem PointValuation.toFun_pos (w : SeminormPoint vk Ω) (hR : w.R = ⊤) {c : Ω} (hc : c ≠ 0) : 0 < w.v c := by
  refine lt_of_le_of_ne (w.nonneg c) (fun h => ?_)
  have := (w.supp c (by simp [hR])).1 h.symm
  exact this ⟨by simp [hR], hc, by simp [hR]⟩

theorem isBoundedOnPolydisc_iff_of_support_eq_top (w : SeminormPoint vk Ω) (hR : w.R = ⊤) {ρ : σ → ℝ} {F : MvPowerSeries σ Ω} {t : ℝ} :
    IsBoundedOnPolydisc w ρ F t ↔ ∀ d, w.v (coeff d F) * radiusPow ρ d ≤ t :=
  ⟨fun h => h.2, fun h => ⟨fun d => by simp [hR], h⟩⟩

theorem radiusPow_nonneg {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (d : σ →₀ ℕ) : 0 ≤ radiusPow ρ d := by
  unfold radiusPow; exact Finset.prod_nonneg fun i _ => pow_nonneg (hρ i) _

theorem isBoundedOnPolydisc_zero (w : SeminormPoint vk Ω) (hR : w.R = ⊤) {ρ : σ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    IsBoundedOnPolydisc w ρ (0 : MvPowerSeries σ Ω) t :=
  (isBoundedOnPolydisc_iff_of_support_eq_top w hR).2 fun d => by simp [PointValuation.toFun_zero, ht]

theorem isBoundedOnPolydisc_of_coeff (w : SeminormPoint vk Ω) (hR : w.R = ⊤) {ρ : σ → ℝ} {F : MvPowerSeries σ Ω} {t : ℝ}
    (h : ∀ d, ∃ G' : MvPowerSeries σ Ω, IsBoundedOnPolydisc w ρ G' t ∧ coeff d F = coeff d G') : IsBoundedOnPolydisc w ρ F t := by
  refine (isBoundedOnPolydisc_iff_of_support_eq_top w hR).2 fun d => ?_
  obtain ⟨G', hG, he⟩ := h d
  rw [he]; exact hG.2 d

variable (hWeightedBoundProperties : WeightedBoundProperties vk)
include hWeightedBoundProperties

theorem isBoundedOnPolydisc_neg (w : SeminormPoint vk Ω) {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) {F : MvPowerSeries σ Ω} {t : ℝ}
    (hF : IsBoundedOnPolydisc w ρ F t) : IsBoundedOnPolydisc w ρ (-F) t := by
  have h0 : IsBoundedOnPolydisc w ρ (0 : MvPowerSeries σ Ω) t := ⟨fun d => by simp [w.R.zero_mem],
    fun d => by simp [PointValuation.toFun_zero, (hWeightedBoundProperties.nonneg hF).2]⟩
  simpa using (hWeightedBoundProperties.add hρ h0 hF).2

theorem isBoundedOnPolydisc_sum (w : SeminormPoint vk Ω) {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) {ι : Type} (s : Finset ι)
    (F : ι → MvPowerSeries σ Ω) {t : ℝ} (ht : 0 ≤ t) (hF : ∀ i ∈ s, IsBoundedOnPolydisc w ρ (F i) t) :
    IsBoundedOnPolydisc w ρ (∑ i ∈ s, F i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun d => by simp [w.R.zero_mem], fun d => by simp [PointValuation.toFun_zero, ht]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hWeightedBoundProperties.add hρ (hF a (by simp)) (ih fun i hi => hF i (by simp [hi]))).1

theorem isBoundedOnPolydisc_pow (w : SeminormPoint vk Ω) {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) {F : MvPowerSeries σ Ω} {t : ℝ}
    (hF : IsBoundedOnPolydisc w ρ F t) (n : ℕ) : IsBoundedOnPolydisc w ρ (F ^ n) (t ^ n) := by
  induction n with
  | zero =>
    simpa using (hWeightedBoundProperties.const (w := w) hρ).1 1 w.R.one_mem |> fun h => by simpa [w.one] using h
  | succ n ih => rw [pow_succ, pow_succ]; exact hWeightedBoundProperties.mul hρ ih hF

omit hWeightedBoundProperties in
theorem isBoundedOnPolydisc_mul_radius_of_constantCoeff_eq_zero (w : SeminormPoint vk Ω) {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) {F : MvPowerSeries σ Ω} {s c : ℝ}
    (hF : IsBoundedOnPolydisc w ρ F s) (h0 : constantCoeff F = 0) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    IsBoundedOnPolydisc w (fun i => c * ρ i) F (c * s) := by
  refine ⟨hF.1, fun d => ?_⟩
  by_cases hd : d = 0
  · subst hd
    have : coeff (0 : σ →₀ ℕ) F = 0 := by simpa using h0
    rw [this, PointValuation.toFun_zero, zero_mul]
    exact mul_nonneg hc0 (le_trans (mul_nonneg (w.nonneg _) (radiusPow_nonneg hρ 0)) (hF.2 0))
  · have hrp : radiusPow (fun i => c * ρ i) d = c ^ d.degree * radiusPow ρ d := by
      unfold radiusPow
      simp only [mul_pow, Finsupp.prod_mul]
      congr 1
      simp [Finsupp.prod, Finset.prod_pow_eq_pow_sum]
      rfl
    have hdeg : 1 ≤ d.degree := by
      rcases Nat.eq_zero_or_pos d.degree with h | h
      · exact absurd ((Finsupp.degree_eq_zero_iff d).1 h) hd
      · exact h
    have hcd : c ^ d.degree ≤ c := by
      calc c ^ d.degree ≤ c ^ 1 := pow_le_pow_of_le_one hc0 hc1 hdeg
        _ = c := pow_one c
    rw [hrp]
    have h1 := hF.2 d
    have h2 : 0 ≤ w.v (coeff d F) * radiusPow ρ d := mul_nonneg (w.nonneg _) (radiusPow_nonneg hρ d)
    calc w.v (coeff d F) * (c ^ d.degree * radiusPow ρ d)
          = c ^ d.degree * (w.v (coeff d F) * radiusPow ρ d) := by ring
      _ ≤ c * (w.v (coeff d F) * radiusPow ρ d) := mul_le_mul_of_nonneg_right hcd h2
      _ ≤ c * s := mul_le_mul_of_nonneg_left h1 hc0

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBallInvariantUnderSmallPolydisc
