import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.TiltAlgClosed.AlgClosedOfComparison
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.Tilt.TiltFractionField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TiltAlgClosed

open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting

variable (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) [Fact p.Prime] [MixedCharValuedField p w]

theorem exists_root_with_valuation [IsAlgClosed Ω] (d : ℕ) (hd : 1 ≤ d) (x : tiltMaximalIdeal p w) :
    ∃ γ : tiltMaximalIdeal p w, tiltFieldValuation p w γ ^ d = tiltFieldValuation p w x := by
  obtain ⟨y, hy⟩ :=
    IsAlgClosed.exists_pow_nat_eq (untiltField p w x) (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  obtain ⟨z, rfl⟩ := fracSharp_surjective (p := p) (w := w) y
  exact ⟨z, by rw [← norm_fracSharp, ← norm_fracSharp, ← map_pow, hy]⟩

instance instIsAlgClosedTilt [IsAlgClosed Ω] : IsAlgClosed (tiltMaximalIdeal p w) := by
  have hp : w (p : Ω) ≤ w (((p : integers w) : integers w) : Ω) := by simp
  refine isAlgClosed_of_comparison (vF := tiltFieldValuation p w) (w := w) (OF := tiltIntegers p w) (OΩ := integers w)
    (A := integers w ⧸ Ideal.span {(p : integers w)}) isComplete_fracValuation integers_fracValuation (isIntegers w)
    (reduction (p : integers w) hp 0) (Ideal.Quotient.mk _) (reduction_surjective _ hp 0) Ideal.Quotient.mk_surjective
    (algebraMap (tiltIntegers p w) (tiltMaximalIdeal p w) (tiltField p (p : integers w))) ?_ (fun x hx => ?_) (fun x hx => ?_)
    (exists_root_with_valuation p w)
  · rw [fracValuation_algebraMap, valuation_flat]
    simpa using (MixedCharValuedField.wp_lt (p := p) (w := w))
  · rw [fracValuation_algebraMap, fracValuation_algebraMap, valuation_flat]
    simpa using (reduction_eq_zero_iff (p : integers w) hp 0 x).1 hx
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_p_pos (w := w) p) hx
    refine ⟨n, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, mem_span_p]
    have h1 : w (((x ^ n : integers w) : integers w) : Ω) = w (algebraMap (integers w) Ω x) ^ n := by
      rw [← map_pow]; rfl
    rw [h1]
    exact hn.le

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TiltAlgClosed
