import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.SemistableReductionBlowups.Defs
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.ValuationsOnLines.TranscendentalResidue
open Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.LineBlowup

theorem and_of_forall_mem : semistableReductionBundle.{u} := by
  intro hK E K _ _ _ _ vE v h t hϖ ht hg hc
  let _ := FormalSmoothness.integralAlgebra vE v h
  obtain ⟨α₀, hα⟩ := hc
  set uu : K := t - algebraMap E K α₀ with huu
  have hu0 : uu ≠ 0 := AffineLine.sub_ne_zero_of_transcendental ht α₀
  have hr : 0 < v uu := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 hu0)
  have key := hK E K vE v h t hϖ ht hg α₀ hα
  intro S
  classical
  have hreq := SemistableReductionCriterion.finset S (P := fun (a : v.integer) (c c' : E) => c ≠ 0 → c' ≠ 0 →
      ∃ b ∈ semistableReductionBlowup vE uu c c', v b = 1 ∧ (a : K) * b ∈ semistableReductionBlowup vE uu c c') (of_true hr hϖ)
      (fun a _ => key (a : K) a.2)
  obtain ⟨c, c', hc, hc'0, hc', H⟩ := hreq.exists
  have hcv0 : vE c ≠ 0 := (lt_of_le_of_lt zero_le (hr.trans hc)).ne'
  have hc0 : c ≠ 0 := fun e => hcv0 (by rw [e, map_zero])
  have hc'0' : c' ≠ 0 := fun e => hc'0.ne' (by rw [e, map_zero])
  have hx1 : v (uu / algebraMap E K c) ≤ 1 := by
    rw [map_div₀, h]; exact div_le_one_of_le₀ hc.le zero_le
  have hy1 : v (algebraMap E K c' / uu) ≤ 1 := by
    rw [map_div₀, h]; exact div_le_one_of_le₀ hc'.le zero_le
  have hγ1 : vE (c' / c) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ (hc'.le.trans hc.le) zero_le
  let x : v.integer := ⟨uu / algebraMap E K c, hx1⟩
  let y : v.integer := ⟨algebraMap E K c' / uu, hy1⟩
  let γ : vE.integer := ⟨c' / c, hγ1⟩
  have hc'K : algebraMap E K c ≠ 0 := (map_ne_zero (algebraMap E K)).2 hc0
  have hxy : x * y = algebraMap vE.integer v.integer γ := by
    apply Subtype.ext
    change uu / algebraMap E K c * (algebraMap E K c' / uu) = algebraMap E K (c' / c)
    rw [map_div₀]
    field_simp
  refine ⟨x, y, γ, hxy, ?_,
    AffineLine.transcendental_of_isIntegral vE v h x (AffineLine.transcendental_mul_add ht α₀ hc0), fun a ha => ?_⟩
  · intro h0
    have : (algebraMap E K (c' / c)) = 0 := congrArg Subtype.val h0
    rw [map_eq_zero_iff _ (algebraMap E K).injective] at this
    exact div_ne_zero hc'0' hc0 this
  · apply AffineLine.valuation_eq_of_residue_eq vE v h {x, y} a
    rw [Set.image_insert_eq, Set.image_singleton]
    exact H a ha hc0 hc'0'

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.LineBlowup
