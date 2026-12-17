import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.LiftMultiplicativity
open scoped NNReal Topology
open Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TeichmullerRepresentatives
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AnalyticFrame

variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}

noncomputable def scaling (P₀ : Subfield P) (y : P) : P :=
  open Classical in if h : ∃ c ∈ P₀, ‖c‖ = ‖y‖ then h.choose else 1

section
variable [CharP P p] [Fact p.Prime] {P₀ N : Subfield P} {A : Subring P} {s : ℕ} {z : Fin s → P}
  {zs : Fin s → PowerSeries P} {φ₁ : P → PowerSeries P} {ε : ℝ} (H : Hypotheses p P₀ N A z zs φ₁ ε)
include H

theorem Hypotheses.section_spec (y : P) : scaling P₀ y ∈ P₀ ∧ ‖scaling P₀ y‖ = ‖y‖ := by
  have h : ∃ c ∈ P₀, ‖c‖ = ‖y‖ := H.scal.2 ‖y‖ (norm_nonneg y)
  unfold scaling; rw [dif_pos h]; exact h.choose_spec

theorem Hypotheses.exists_large_index (y : P) : ∃ c ∈ P₀, c ≠ 0 ∧ ‖y‖ ≤ ‖c‖ := by
  obtain ⟨c, hc, hn⟩ := H.scal.2 (max ‖y‖ 1) (le_max_of_le_right zero_le_one)
  refine ⟨c, hc, fun h0 => ?_, hn ▸ le_max_left _ _⟩
  rw [h0, norm_zero] at hn
  linarith [le_max_right ‖y‖ 1]

theorem Hypotheses.exists_large_index_pow (y y' : P) : ∃ c ∈ P₀, c ≠ 0 ∧ ‖y‖ ≤ ‖c‖ ∧ ‖y'‖ ≤ ‖c‖ := by
  obtain ⟨c, hc, hn⟩ := H.scal.2 (max (max ‖y‖ ‖y'‖) 1) (le_max_of_le_right zero_le_one)
  refine ⟨c, hc, fun h0 => ?_, hn ▸ (le_max_left _ _).trans (le_max_left _ _),
    hn ▸ (le_max_right _ _).trans (le_max_left _ _)⟩
  rw [h0, norm_zero] at hn
  linarith [le_max_right (max ‖y‖ ‖y'‖) 1]

theorem Hypotheses.isUnit_div {y c : P} (hy : y ∈ A) (hc : c ∈ P₀) (hyc : ‖y‖ ≤ ‖c‖) : unitSubgroup A (y / c) := by
  refine ⟨?_, ?_⟩
  · rw [div_eq_mul_inv]; exact A.mul_mem hy (H.h0A (P₀.inv_mem hc))
  · rw [norm_div]; exact div_le_one_of_le₀ hyc (norm_nonneg _)

noncomputable def extension (H : Hypotheses p P₀ N A z zs φ₁ ε) (y : P) : PowerSeries P :=
  PowerSeries.C (scaling P₀ y) * linearMap p A z zs φ₁ (y / scaling P₀ y)

theorem Hypotheses.eq_of_ext {y c : P} (hy : y ∈ A) (hc : c ∈ P₀) (hc0 : c ≠ 0) (hyc : ‖y‖ ≤ ‖c‖) :
    extension H y = PowerSeries.C c * linearMap p A z zs φ₁ (y / c) := by
  obtain ⟨hd, hdn⟩ := H.section_spec y
  unfold extension
  by_cases hy0 : y = 0
  · have : scaling P₀ y = 0 := by rw [← norm_eq_zero, hdn, hy0, norm_zero]
    simp [this, hy0, H.lift_zero]
  · have hd0 : scaling P₀ y ≠ 0 := by rw [← norm_ne_zero_iff, hdn]; exact norm_ne_zero_iff.2 hy0
    have hdc : scaling P₀ y / c ∈ P₀ := P₀.div_mem hd hc
    have hdc1 : ‖scaling P₀ y / c‖ ≤ 1 := by
      rw [norm_div, hdn]; exact div_le_one_of_le₀ hyc (norm_nonneg _)
    have e : y / c = (scaling P₀ y / c) * (y / scaling P₀ y) := by field_simp
    rw [e, H.lift_mul ⟨H.h0A hdc, hdc1⟩ (H.isUnit_div hy hd hdn.ge), H.lift_const hdc hdc1, ← mul_assoc, ← map_mul,
      mul_div_cancel₀ _ hc0]

noncomputable def Hypotheses.toRingHom : A →+* PowerSeries P where
  toFun y := extension H y
  map_one' := by
    show extension H (1 : P) = 1
    rw [H.eq_of_ext A.one_mem P₀.one_mem one_ne_zero (le_refl _)]
    simp [H.lift_one]
  map_mul' y y' := by
    obtain ⟨c, hc, hc0, hyc⟩ := H.exists_large_index y
    obtain ⟨c', hc', hc0', hyc'⟩ := H.exists_large_index y'
    simp only [Subring.coe_mul]
    rw [H.eq_of_ext y.2 hc hc0 hyc, H.eq_of_ext y'.2 hc' hc0' hyc',
      H.eq_of_ext (A.mul_mem y.2 y'.2) (P₀.mul_mem hc hc') (mul_ne_zero hc0 hc0')
        (by rw [norm_mul, norm_mul]; exact mul_le_mul hyc hyc' (norm_nonneg _) (norm_nonneg _))]
    have e : (y : P) * y' / (c * c') = (y / c) * (y' / c') := by field_simp
    rw [e, H.lift_mul (H.isUnit_div y.2 hc hyc) (H.isUnit_div y'.2 hc' hyc'), map_mul]
    ring
  map_zero' := by
    show extension H (0 : P) = 0
    rw [H.eq_of_ext A.zero_mem P₀.one_mem one_ne_zero (by simp)]
    simp [H.lift_zero]
  map_add' y y' := by
    obtain ⟨c, hc, hc0, h1, h2⟩ := H.exists_large_index_pow (y : P) (y' : P)
    simp only [Subring.coe_add]
    rw [H.eq_of_ext y.2 hc hc0 h1, H.eq_of_ext y'.2 hc hc0 h2,
      H.eq_of_ext (A.add_mem y.2 y'.2) hc hc0 ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)),
      add_div, H.lift_add (H.isUnit_div y.2 hc h1) (H.isUnit_div y'.2 hc h2), mul_add]

theorem Hypotheses.liftHom_apply (y : A) : H.toRingHom y = extension H y := rfl

theorem Hypotheses.lift_exists : ∃ φ : A →+* PowerSeries P, (∀ y : A, RadiusLe N ‖(y : P)‖ (φ y) ∧ PowerSeries.coeff 0 (φ y) = y) ∧
    ∀ y : A, ‖(y : P)‖ ≤ 1 → RadiusLe N ε (φ y - φ₁ y) := by
  refine ⟨H.toRingHom, fun y => ?_, fun y hy => ?_⟩
  · obtain ⟨hd, hdn⟩ := H.section_spec (y : P)
    have hU : unitSubgroup A ((y : P) / scaling P₀ y) := H.isUnit_div y.2 hd hdn.ge
    rw [H.liftHom_apply, extension]
    refine ⟨le_iff_forall_coeff.2 ⟨mul_mem (C_mem_subring (H.hAN (H.h0A hd))) (H.lift_mem hU), ?_⟩, ?_⟩
    · exact ((isBounded_C hdn.le).mul (H.norm_lift_le hU)).mono (le_of_eq (mul_one _))
    · rw [PowerSeries.coeff_C_mul, H.lift_constantCoeff hU]
      by_cases hy0 : (y : P) = 0
      · rw [hy0, zero_div, mul_zero]
      · have hd0 : scaling P₀ (y : P) ≠ 0 := by
          rw [← norm_ne_zero_iff, hdn]; exact norm_ne_zero_iff.2 hy0
        exact mul_div_cancel₀ _ hd0
  · have hU : unitSubgroup A (y : P) := ⟨y.2, hy⟩
    rw [H.liftHom_apply, H.eq_of_ext y.2 P₀.one_mem one_ne_zero (by simpa using hy), map_one, one_mul, div_one]
    exact le_iff_forall_coeff.2 ⟨sub_mem (H.lift_mem hU) (le_iff_forall_coeff.1 (H.a y y.2 hy).1).1, H.norm_lift_le_of_near_zero hU⟩

end
