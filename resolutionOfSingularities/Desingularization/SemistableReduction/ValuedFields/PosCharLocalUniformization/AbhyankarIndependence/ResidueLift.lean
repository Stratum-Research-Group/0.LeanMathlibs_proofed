import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.PerfectResidueField
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem residue_one : rationalRank w (1 : Ω) = 1 := by
  unfold rationalRank
  rw [dif_pos (by simp)]
  exact map_one (IsLocalRing.residue _)

theorem residue_add {a b : Ω} (ha : w a ≤ 1) (hb : w b ≤ 1) : rationalRank w (a + b) = rationalRank w a + rationalRank w b := by
  have hab : w (a + b) ≤ 1 := (w.map_add _ _).trans (max_le ha hb)
  unfold rationalRank
  rw [dif_pos hab, dif_pos ha, dif_pos hb, ← map_add]
  rfl

theorem residue_neg {a : Ω} (ha : w a ≤ 1) : rationalRank w (-a) = -rationalRank w a := by
  have ha' : w (-a) ≤ 1 := by rw [w.map_neg]; exact ha
  unfold rationalRank
  rw [dif_pos ha', dif_pos ha, ← map_neg]
  rfl

theorem residue_eq_zero_of_lt {a : Ω} (ha : w a < 1) : rationalRank w a = 0 := by
  unfold rationalRank
  rw [dif_pos ha.le, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff]
  rintro ⟨u, hu⟩
  have h0 : ((u : w.valuationSubring) : Ω) *
      (((u⁻¹ : (w.valuationSubring)ˣ) : w.valuationSubring) : Ω) = 1 := by
    rw [← MulMemClass.coe_mul, u.mul_inv, OneMemClass.coe_one]
  have h1 := congrArg w h0
  rw [map_mul, map_one] at h1
  have h2 : w ((u⁻¹ : (w.valuationSubring)ˣ) : Ω) ≤ 1 :=
    (Valuation.mem_valuationSubring_iff w _).1 (u⁻¹ : (w.valuationSubring)ˣ).1.2
  have hu' : ((u : w.valuationSubring) : Ω) = a := by rw [hu]
  rw [hu'] at h1
  have : w a * w ((u⁻¹ : (w.valuationSubring)ˣ) : Ω) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) h2) ha
  rw [h1] at this
  exact lt_irrefl _ this
end

theorem exists_lift_residueField {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {C : Subfield Ω}
    (K : IntermediateField C Ω) {y : residueFieldKaehler w} (hy : y ∈ residueFieldAt w K) :
    ∃ a ∈ K, w a ≤ 1 ∧ rationalRank w a = y := by
  induction hy using Subfield.closure_induction with
  | mem y hy =>
    obtain ⟨a, ⟨haK, ha⟩, rfl⟩ := hy
    exact ⟨a, haK, ha, rfl⟩
  | one => exact ⟨1, one_mem K, by simp, residue_one w⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, haK, ha, rfl⟩ := hy
    obtain ⟨b, hbK, hb, rfl⟩ := hz
    exact ⟨a + b, add_mem haK hbK, (w.map_add _ _).trans (max_le ha hb), residue_add w ha hb⟩
  | neg y _ hy =>
    obtain ⟨a, haK, ha, rfl⟩ := hy
    exact ⟨-a, neg_mem haK, by rw [w.map_neg]; exact ha, residue_neg w ha⟩
  | mul y z _ _ hy hz =>
    obtain ⟨a, haK, ha, rfl⟩ := hy
    obtain ⟨b, hbK, hb, rfl⟩ := hz
    exact ⟨a * b, mul_mem haK hbK, by rw [map_mul]; exact mul_le_one' ha hb, residue_mul w ha hb⟩
  | inv y _ hy =>
    obtain ⟨a, haK, ha, rfl⟩ := hy
    rcases lt_or_eq_of_le ha with h | h
    · refine ⟨0, zero_mem K, by simp, ?_⟩
      rw [residue_eq_zero_of_lt w h, inv_zero, residue_eq_zero_of_lt w (by simp)]
    · have ha0 : a ≠ 0 := by
        intro h0
        rw [h0, map_zero] at h
        exact zero_ne_one h
      have hi : w a⁻¹ ≤ 1 := by rw [map_inv₀, h, inv_one]
      refine ⟨a⁻¹, inv_mem haK, hi, ?_⟩
      have h1 : rationalRank w a⁻¹ * rationalRank w a = 1 := by
        rw [← residue_mul w hi ha, inv_mul_cancel₀ ha0, residue_one]
      exact eq_inv_of_mul_eq_one_left h1

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation
