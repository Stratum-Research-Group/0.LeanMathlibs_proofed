import Desingularization.SemistableReduction.LevelSubgroups.TeichmullerLimitMultiplicativity
open scoped NNReal Topology
open Filter

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.TeichmullerLift
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AnalyticFrames

variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}

noncomputable def normRepresentative (P₀ : Subfield P) (y : P) : P :=
  open Classical in if h : ∃ c ∈ P₀, ‖c‖ = ‖y‖ then h.choose else 1

section
variable [CharP P p] [Fact p.Prime] {P₀ N : Subfield P} {A : Subring P} {s : ℕ} {z : Fin s → P}
  {zs : Fin s → PowerSeries P} {φ₁ : P → PowerSeries P} {ε : ℝ} (H : TeichmullerLiftHypotheses p P₀ N A z zs φ₁ ε)
include H

theorem TeichmullerLiftHypotheses.normRepresentative_mem_and_norm_eq (y : P) : normRepresentative P₀ y ∈ P₀ ∧ ‖normRepresentative P₀ y‖ = ‖y‖ := by
  have h : ∃ c ∈ P₀, ‖c‖ = ‖y‖ := H.scal.2 ‖y‖ (norm_nonneg y)
  unfold normRepresentative; rw [dif_pos h]; exact h.choose_spec

theorem TeichmullerLiftHypotheses.exists_ne_zero_norm_le (y : P) : ∃ c ∈ P₀, c ≠ 0 ∧ ‖y‖ ≤ ‖c‖ := by
  obtain ⟨c, hc, hn⟩ := H.scal.2 (max ‖y‖ 1) (le_max_of_le_right zero_le_one)
  refine ⟨c, hc, fun h0 => ?_, hn ▸ le_max_left _ _⟩
  rw [h0, norm_zero] at hn
  linarith [le_max_right ‖y‖ 1]

theorem TeichmullerLiftHypotheses.exists_ne_zero_norm_le_both (y y' : P) : ∃ c ∈ P₀, c ≠ 0 ∧ ‖y‖ ≤ ‖c‖ ∧ ‖y'‖ ≤ ‖c‖ := by
  obtain ⟨c, hc, hn⟩ := H.scal.2 (max (max ‖y‖ ‖y'‖) 1) (le_max_of_le_right zero_le_one)
  refine ⟨c, hc, fun h0 => ?_, hn ▸ (le_max_left _ _).trans (le_max_left _ _),
    hn ▸ (le_max_right _ _).trans (le_max_left _ _)⟩
  rw [h0, norm_zero] at hn
  linarith [le_max_right (max ‖y‖ ‖y'‖) 1]

theorem TeichmullerLiftHypotheses.inUnitBall_div {y c : P} (hy : y ∈ A) (hc : c ∈ P₀) (hyc : ‖y‖ ≤ ‖c‖) : InUnitBall A (y / c) := by
  refine ⟨?_, ?_⟩
  · rw [div_eq_mul_inv]; exact A.mul_mem hy (H.h0A (P₀.inv_mem hc))
  · rw [norm_div]; exact div_le_one_of_le₀ hyc (norm_nonneg _)

noncomputable def extension (H : TeichmullerLiftHypotheses p P₀ N A z zs φ₁ ε) (y : P) : PowerSeries P :=
  PowerSeries.C (normRepresentative P₀ y) * liftLimit p A z zs φ₁ (y / normRepresentative P₀ y)

theorem TeichmullerLiftHypotheses.extension_eq {y c : P} (hy : y ∈ A) (hc : c ∈ P₀) (hc0 : c ≠ 0) (hyc : ‖y‖ ≤ ‖c‖) :
    extension H y = PowerSeries.C c * liftLimit p A z zs φ₁ (y / c) := by
  obtain ⟨hd, hdn⟩ := H.normRepresentative_mem_and_norm_eq y
  unfold extension
  by_cases hy0 : y = 0
  · have : normRepresentative P₀ y = 0 := by rw [← norm_eq_zero, hdn, hy0, norm_zero]
    simp [this, hy0, H.liftLimit_zero]
  · have hd0 : normRepresentative P₀ y ≠ 0 := by rw [← norm_ne_zero_iff, hdn]; exact norm_ne_zero_iff.2 hy0
    have hdc : normRepresentative P₀ y / c ∈ P₀ := P₀.div_mem hd hc
    have hdc1 : ‖normRepresentative P₀ y / c‖ ≤ 1 := by rw [norm_div, hdn]; exact div_le_one_of_le₀ hyc (norm_nonneg _)
    have e : y / c = (normRepresentative P₀ y / c) * (y / normRepresentative P₀ y) := by field_simp
    rw [e, H.liftLimit_mul ⟨H.h0A hdc, hdc1⟩ (H.inUnitBall_div hy hd hdn.ge), H.liftLimit_const hdc hdc1, ← mul_assoc, ← map_mul,
      mul_div_cancel₀ _ hc0]

noncomputable def TeichmullerLiftHypotheses.ringHom : A →+* PowerSeries P where
  toFun y := extension H y
  map_one' := by
    show extension H (1 : P) = 1
    rw [H.extension_eq A.one_mem P₀.one_mem one_ne_zero (le_refl _)]
    simp [H.liftLimit_one]
  map_mul' y y' := by
    obtain ⟨c, hc, hc0, hyc⟩ := H.exists_ne_zero_norm_le y
    obtain ⟨c', hc', hc0', hyc'⟩ := H.exists_ne_zero_norm_le y'
    simp only [Subring.coe_mul]
    rw [H.extension_eq y.2 hc hc0 hyc, H.extension_eq y'.2 hc' hc0' hyc',
      H.extension_eq (A.mul_mem y.2 y'.2) (P₀.mul_mem hc hc') (mul_ne_zero hc0 hc0')
        (by rw [norm_mul, norm_mul]; exact mul_le_mul hyc hyc' (norm_nonneg _) (norm_nonneg _))]
    have e : (y : P) * y' / (c * c') = (y / c) * (y' / c') := by field_simp
    rw [e, H.liftLimit_mul (H.inUnitBall_div y.2 hc hyc) (H.inUnitBall_div y'.2 hc' hyc'), map_mul]
    ring
  map_zero' := by
    show extension H (0 : P) = 0
    rw [H.extension_eq A.zero_mem P₀.one_mem one_ne_zero (by simp)]
    simp [H.liftLimit_zero]
  map_add' y y' := by
    obtain ⟨c, hc, hc0, h1, h2⟩ := H.exists_ne_zero_norm_le_both (y : P) (y' : P)
    simp only [Subring.coe_add]
    rw [H.extension_eq y.2 hc hc0 h1, H.extension_eq y'.2 hc hc0 h2,
      H.extension_eq (A.add_mem y.2 y'.2) hc hc0 ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)),
      add_div, H.liftLimit_add (H.inUnitBall_div y.2 hc h1) (H.inUnitBall_div y'.2 hc h2), mul_add]

theorem TeichmullerLiftHypotheses.ringHom_apply (y : A) : H.ringHom y = extension H y := rfl

theorem TeichmullerLiftHypotheses.exists_ringHom_restrictedSeries_lift : ∃ φ : A →+* PowerSeries P, (∀ y : A, IsRestrictedGaussNormLE N ‖(y : P)‖ (φ y) ∧ PowerSeries.coeff 0 (φ y) = y) ∧
    ∀ y : A, ‖(y : P)‖ ≤ 1 → IsRestrictedGaussNormLE N ε (φ y - φ₁ y) := by
  refine ⟨H.ringHom, fun y => ?_, fun y hy => ?_⟩
  · obtain ⟨hd, hdn⟩ := H.normRepresentative_mem_and_norm_eq (y : P)
    have hU : InUnitBall A ((y : P) / normRepresentative P₀ y) := H.inUnitBall_div y.2 hd hdn.ge
    rw [H.ringHom_apply, extension]
    refine ⟨isRestrictedGaussNormLE_iff.2 ⟨mul_mem (C_mem_restrictedSeries (H.hAN (H.h0A hd))) (H.liftLimit_mem_restrictedSeries hU), ?_⟩, ?_⟩
    · exact ((coeffsNormLE_C hdn.le).mul (H.coeffsNormLE_one_liftLimit hU)).mono (le_of_eq (mul_one _))
    · rw [PowerSeries.coeff_C_mul, H.coeff_zero_liftLimit hU]
      by_cases hy0 : (y : P) = 0
      · rw [hy0, zero_div, mul_zero]
      · have hd0 : normRepresentative P₀ (y : P) ≠ 0 := by
          rw [← norm_ne_zero_iff, hdn]; exact norm_ne_zero_iff.2 hy0
        exact mul_div_cancel₀ _ hd0
  · have hU : InUnitBall A (y : P) := ⟨y.2, hy⟩
    rw [H.ringHom_apply, H.extension_eq y.2 P₀.one_mem one_ne_zero (by simpa using hy), map_one, one_mul, div_one]
    exact isRestrictedGaussNormLE_iff.2 ⟨sub_mem (H.liftLimit_mem_restrictedSeries hU) (isRestrictedGaussNormLE_iff.1 (H.a y y.2 hy).1).1, H.coeffsNormLE_liftLimit_sub_initial hU⟩

end

end Desingularization.SemistableReduction.AnalyticFrames.TeichmullerLift
