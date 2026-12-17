import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldNearPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace ToricSubalgebra
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem normValuation_lt_normValuation_iff {z z' : Ω} : normValuation Ω z < normValuation Ω z' ↔ ‖z‖ < ‖z'‖ := by
  rw [NormedField.valuation_apply, NormedField.valuation_apply, ← NNReal.coe_lt_coe, coe_nnnorm,
    coe_nnnorm]

theorem normValuation_lt_one_iff {z : Ω} : normValuation Ω z < 1 ↔ ‖z‖ < 1 := by
  rw [NormedField.valuation_apply, ← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]

theorem normValuation_le_one_iff {z : Ω} : normValuation Ω z ≤ 1 ↔ ‖z‖ ≤ 1 := by
  rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]

theorem normValuation_eq_one_iff {z : Ω} : normValuation Ω z = 1 ↔ ‖z‖ = 1 := by
  rw [NormedField.valuation_apply, ← NNReal.coe_inj, coe_nnnorm, NNReal.coe_one]

theorem norm_add_lt_of_norm_lt {a b : Ω} {c : ℝ} (ha : ‖a‖ < c) (hb : ‖b‖ < c) : ‖a + b‖ < c :=
  lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max a b) (max_lt ha hb)

theorem norm_add_le_of_norm_le {a b : Ω} {c : ℝ} (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) : ‖a + b‖ ≤ c :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

def IsNearOne (z : Ω) : Prop := ‖z - 1‖ < 1

theorem IsNearOne.norm_eq_one {z : Ω} (h : IsNearOne z) : ‖z‖ = 1 := by
  have h1 : ‖(1 : Ω)‖ = 1 := norm_one
  have e : z = 1 + (z - 1) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
    (by rw [h1]; exact (ne_of_lt h).symm), h1]
  exact max_eq_left h.le

theorem IsNearOne.mul {z z' : Ω} (h : IsNearOne z) (h' : IsNearOne z') : IsNearOne (z * z') := by
  have e : z * z' - 1 = z * (z' - 1) + (z - 1) := by ring
  unfold IsNearOne
  rw [e]
  exact norm_add_lt_of_norm_lt (by rw [norm_mul, h.norm_eq_one, one_mul]; exact h') h

theorem IsNearOne.inv {z : Ω} (h : IsNearOne z) : IsNearOne z⁻¹ := by
  have hz : z ≠ 0 := by
    intro h0
    have := h.norm_eq_one
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have e : z⁻¹ - 1 = -(z - 1) / z := by field_simp; ring
  unfold IsNearOne
  rw [e, norm_div, norm_neg, h.norm_eq_one, div_one]
  exact h

theorem IsNearOne.pow {z : Ω} (h : IsNearOne z) (n : ℕ) : IsNearOne (z ^ n) := by
  induction n with
  | zero => unfold IsNearOne; simp
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem IsNearOne.zpow {z : Ω} (h : IsNearOne z) (n : ℤ) : IsNearOne (z ^ n) := by
  rcases n with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]; exact h.pow n
  · rw [zpow_negSucc]; exact (h.pow _).inv

theorem IsNearOne.prod {ι : Type} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, IsNearOne (f i)) :
    IsNearOne (∏ i ∈ s, f i) :=
  Finset.prod_induction f IsNearOne (fun _ _ ha hb => ha.mul hb) (by unfold IsNearOne; simp) h

section
variable {R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (π : R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)

def IsFractionNonvanishingAt (s : Ω) : Prop := ∃ a b : R, π b ≠ 0 ∧ s = (a : Ω) / b

open Classical in
noncomputable def evalFraction (s : Ω) : Ω :=
  if h : IsFractionNonvanishingAt π s then π h.choose / π h.choose_spec.choose else 0

variable {π}

theorem coe_ne_zero_of_apply_ne_zero {b : R} (hb : π b ≠ 0) : (b : Ω) ≠ 0 := by
  intro h
  apply hb
  rw [show b = 0 from Subtype.ext h, map_zero]

theorem evalFraction_eq_div {s : Ω} {a b : R} (hb : π b ≠ 0) (hs : s = (a : Ω) / b) :
    evalFraction π s = π a / π b := by
  have hg : IsFractionNonvanishingAt π s := ⟨a, b, hb, hs⟩
  rw [evalFraction, dif_pos hg]
  obtain ⟨hb', hs'⟩ := hg.choose_spec.choose_spec
  set a' := hg.choose
  set b' := hg.choose_spec.choose
  have h1 : (a : Ω) * b' = a' * b := by
    rw [← div_eq_div_iff (coe_ne_zero_of_apply_ne_zero hb) (coe_ne_zero_of_apply_ne_zero hb'), ← hs, ← hs']
  have h2 : a * b' = a' * b := Subtype.ext h1
  have h3 := congrArg π h2
  rw [map_mul, map_mul] at h3
  rw [div_eq_div_iff hb' hb]
  exact h3.symm

theorem isFractionNonvanishingAt_coe (r : R) : IsFractionNonvanishingAt π r := ⟨r, 1, by rw [map_one]; exact one_ne_zero, by simp⟩

theorem evalFraction_coe (r : R) : evalFraction π r = π r := by
  rw [evalFraction_eq_div (a := r) (b := 1) (by rw [map_one]; exact one_ne_zero) (by simp), map_one, div_one]

theorem evalFraction_add {s t : Ω} (hs : IsFractionNonvanishingAt π s) (ht : IsFractionNonvanishingAt π t) :
    IsFractionNonvanishingAt π (s + t) ∧ evalFraction π (s + t) = evalFraction π s + evalFraction π t := by
  obtain ⟨a, b, hb, rfl⟩ := hs
  obtain ⟨c, d, hd, rfl⟩ := ht
  have hbd : π (b * d) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hd
  have he : (a : Ω) / b + c / d = ((a * d + b * c : R) : Ω) / ((b * d : R) : Ω) := by
    push_cast
    field_simp [coe_ne_zero_of_apply_ne_zero hb, coe_ne_zero_of_apply_ne_zero hd]
  refine ⟨⟨_, _, hbd, he⟩, ?_⟩
  rw [evalFraction_eq_div hbd he, evalFraction_eq_div hb rfl, evalFraction_eq_div hd rfl]
  simp only [map_add, map_mul]
  field_simp

theorem evalFraction_mul {s t : Ω} (hs : IsFractionNonvanishingAt π s) (ht : IsFractionNonvanishingAt π t) :
    IsFractionNonvanishingAt π (s * t) ∧ evalFraction π (s * t) = evalFraction π s * evalFraction π t := by
  obtain ⟨a, b, hb, rfl⟩ := hs
  obtain ⟨c, d, hd, rfl⟩ := ht
  have hbd : π (b * d) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hd
  have he : (a : Ω) / b * (c / d) = ((a * c : R) : Ω) / ((b * d : R) : Ω) := by
    push_cast
    field_simp [coe_ne_zero_of_apply_ne_zero hb, coe_ne_zero_of_apply_ne_zero hd]
  refine ⟨⟨_, _, hbd, he⟩, ?_⟩
  rw [evalFraction_eq_div hbd he, evalFraction_eq_div hb rfl, evalFraction_eq_div hd rfl]
  simp only [map_mul]
  field_simp

theorem evalFraction_div {s t : Ω} (hs : IsFractionNonvanishingAt π s) (ht : IsFractionNonvanishingAt π t) (h0 : evalFraction π t ≠ 0) :
    IsFractionNonvanishingAt π (s / t) ∧ evalFraction π (s / t) = evalFraction π s / evalFraction π t := by
  obtain ⟨a, b, hb, rfl⟩ := hs
  obtain ⟨c, d, hd, rfl⟩ := ht
  rw [evalFraction_eq_div hd rfl] at h0
  have hc : π c ≠ 0 := fun h => h0 (by rw [h, zero_div])
  have hbc : π (b * c) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hc
  have he : (a : Ω) / b / (c / d) = ((a * d : R) : Ω) / ((b * c : R) : Ω) := by
    push_cast
    field_simp [coe_ne_zero_of_apply_ne_zero hb, coe_ne_zero_of_apply_ne_zero hd, coe_ne_zero_of_apply_ne_zero hc]
  refine ⟨⟨_, _, hbc, he⟩, ?_⟩
  rw [evalFraction_eq_div hbc he, evalFraction_eq_div hb rfl, evalFraction_eq_div hd rfl]
  simp only [map_mul]
  field_simp
end

end ToricSubalgebra
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
