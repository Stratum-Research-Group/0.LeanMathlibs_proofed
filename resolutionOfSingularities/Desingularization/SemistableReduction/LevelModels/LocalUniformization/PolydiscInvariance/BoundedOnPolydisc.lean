import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RadiusPow
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightedBoundProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ σ' : Type}

theorem isBoundedOnPolydisc_mono {w : SeminormPoint vk K} {ρ ρ' : σ → ℝ} {F : MvPowerSeries σ K} {t t' : ℝ}
    (hF : IsBoundedOnPolydisc w ρ F t) (hρ : ∀ i, 0 ≤ ρ' i ∧ ρ' i ≤ ρ i) (ht : t ≤ t') : IsBoundedOnPolydisc w ρ' F t' :=
  ⟨hF.1, fun d => (mul_le_mul_of_nonneg_left (radiusPow_mono hρ d) (w.nonneg _)).trans ((hF.2 d).trans ht)⟩

theorem toFun_constantCoeff_le_and_nonneg {w : SeminormPoint vk K} {ρ : σ → ℝ} {F : MvPowerSeries σ K} {t : ℝ}
    (hF : IsBoundedOnPolydisc w ρ F t) : w.v (constantCoeff F) ≤ t ∧ 0 ≤ t := by
  have h := hF.2 0
  rw [radiusPow_zero, mul_one, coeff_zero_eq_constantCoeff_apply] at h
  exact ⟨h, (w.nonneg _).trans h⟩

theorem isBoundedOnPolydisc_C {w : SeminormPoint vk K} {ρ : σ → ℝ} {f : K} (hf : f ∈ w.R) : IsBoundedOnPolydisc w ρ (C f) (w.v f) := by
  classical
  refine ⟨fun d => ?_, fun d => ?_⟩
  · rw [coeff_C]; split_ifs
    · exact hf
    · exact w.R.zero_mem
  · rw [coeff_C]; split_ifs with h
    · rw [h, radiusPow_zero, mul_one]
    · rw [toFun_zero, zero_mul]; exact w.nonneg f

theorem isBoundedOnPolydisc_X {w : SeminormPoint vk K} {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (i : σ) : IsBoundedOnPolydisc w ρ (X i) (ρ i) := by
  classical
  refine ⟨fun d => ?_, fun d => ?_⟩
  · rw [coeff_X]; split_ifs
    · exact w.R.one_mem
    · exact w.R.zero_mem
  · rw [coeff_X]; split_ifs with h
    · rw [h, w.one, one_mul, radiusPow_single]
    · rw [toFun_zero, zero_mul]; exact hρ i

theorem isBoundedOnPolydisc_C_and_X {w : SeminormPoint vk K} {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) :
    (∀ f ∈ w.R, IsBoundedOnPolydisc w ρ (C f) (w.v f)) ∧ ∀ i, IsBoundedOnPolydisc w ρ (X i) (ρ i) :=
  ⟨fun _ hf => isBoundedOnPolydisc_C hf, isBoundedOnPolydisc_X hρ⟩

theorem isBoundedOnPolydisc_add_and_sub {w : SeminormPoint vk K} {ρ : σ → ℝ} {F G : MvPowerSeries σ K} {t : ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (hF : IsBoundedOnPolydisc w ρ F t) (hG : IsBoundedOnPolydisc w ρ G t) : IsBoundedOnPolydisc w ρ (F + G) t ∧ IsBoundedOnPolydisc w ρ (F - G) t := by
  refine ⟨⟨fun d => ?_, fun d => ?_⟩, ⟨fun d => ?_, fun d => ?_⟩⟩
  · rw [map_add]; exact w.R.add_mem (hF.1 d) (hG.1 d)
  · rw [map_add]
    calc w.v (coeff d F + coeff d G) * radiusPow ρ d ≤ max (w.v (coeff d F)) (w.v (coeff d G)) * radiusPow ρ d :=
          mul_le_mul_of_nonneg_right (w.add _ (hF.1 d) _ (hG.1 d)) (radiusPow_nonneg hρ d)
      _ = max (w.v (coeff d F) * radiusPow ρ d) (w.v (coeff d G) * radiusPow ρ d) := max_mul_of_nonneg _ _ (radiusPow_nonneg hρ d)
      _ ≤ t := max_le (hF.2 d) (hG.2 d)
  · rw [map_sub]; exact w.R.sub_mem (hF.1 d) (hG.1 d)
  · rw [map_sub]
    calc w.v (coeff d F - coeff d G) * radiusPow ρ d ≤ max (w.v (coeff d F)) (w.v (coeff d G)) * radiusPow ρ d :=
          mul_le_mul_of_nonneg_right (toFun_sub_le_max w (hF.1 d) (hG.1 d)) (radiusPow_nonneg hρ d)
      _ = max (w.v (coeff d F) * radiusPow ρ d) (w.v (coeff d G) * radiusPow ρ d) := max_mul_of_nonneg _ _ (radiusPow_nonneg hρ d)
      _ ≤ t := max_le (hF.2 d) (hG.2 d)

theorem isBoundedOnPolydisc_mul {w : SeminormPoint vk K} {ρ : σ → ℝ} {F G : MvPowerSeries σ K} {s t : ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (hF : IsBoundedOnPolydisc w ρ F s) (hG : IsBoundedOnPolydisc w ρ G t) : IsBoundedOnPolydisc w ρ (F * G) (s * t) := by
  classical
  have hs := (toFun_constantCoeff_le_and_nonneg hF).2
  have ht := (toFun_constantCoeff_le_and_nonneg hG).2
  have key : ∀ d, coeff d (F * G) ∈ w.R ∧ w.v (coeff d (F * G)) * radiusPow ρ d ≤ s * t := by
    intro d
    rw [coeff_mul]
    refine toFun_sum_mul_le w _ _ (radiusPow_nonneg hρ d) (mul_nonneg hs ht) (fun x hx => ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h1 := hF.1 x.1
    have h2 := hG.1 x.2
    refine ⟨w.R.mul_mem h1 h2, ?_⟩
    rw [w.mul _ h1 _ h2, ← hx, radiusPow_add]
    calc w.v (coeff x.1 F) * w.v (coeff x.2 G) * (radiusPow ρ x.1 * radiusPow ρ x.2)
        = (w.v (coeff x.1 F) * radiusPow ρ x.1) * (w.v (coeff x.2 G) * radiusPow ρ x.2) := by ring
      _ ≤ s * t := mul_le_mul (hF.2 x.1) (hG.2 x.2)
          (mul_nonneg (w.nonneg _) (radiusPow_nonneg hρ _)) hs
  exact ⟨fun d => (key d).1, fun d => (key d).2⟩

theorem isBoundedOnPolydisc_one_of_hasCenter {w : SeminormPoint vk K} {R : Subalgebra vk.integer K} {ρ : σ → ℝ} {F : MvPowerSeries σ K}
    (hw : w.HasCenter R) (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) (hF : HasCoeffsIn R F) : IsBoundedOnPolydisc w ρ F 1 := by
  refine ⟨fun d => hw.1 (hF d), fun d => ?_⟩
  have h1 : radiusPow ρ d ≤ 1 := by
    have := radiusPow_mono (ρ := fun _ => (1 : ℝ)) hρ d
    rwa [radiusPow_one] at this
  have h2 := (hw.2 _ (hF d)).1
  calc w.v (coeff d F) * radiusPow ρ d ≤ 1 * 1 :=
        mul_le_mul h2 h1 (radiusPow_nonneg (fun i => (hρ i).1) d) zero_le_one
    _ = 1 := one_mul 1

theorem gaussNorm_le_iff_isBoundedOnPolydisc {w : SeminormPoint vk K} {F : MvPowerSeries σ K} {s t : ℝ} (hF : IsBoundedOnPolydisc w (fun _ => 1) F s) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w F ≤ t ↔ IsBoundedOnPolydisc w (fun _ => 1) F t := by
  have hb : BddAbove (Set.range fun d => w.v (coeff d F)) := by
    refine ⟨s, ?_⟩
    rintro _ ⟨d, rfl⟩
    have := hF.2 d
    rwa [radiusPow_one, mul_one] at this
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm
  rw [ciSup_le_iff hb]
  unfold IsBoundedOnPolydisc
  simp only [radiusPow_one, mul_one]
  exact ⟨fun h => ⟨hF.1, h⟩, fun h => h.2⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightedBoundProperties
