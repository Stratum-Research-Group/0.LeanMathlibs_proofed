import Mathlib.RingTheory.Perfectoid.Untilt
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationSetting
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting

class MixedCharValuedField (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) : Prop where
  wp_lt : w (p : Ω) < 1
  wp_ne : w (p : Ω) ≠ 0
  complete : PositiveCharacteristic.IsCompleteValuation w

class HasPthRoots (p : ℕ) (Ω : Type u) [Field Ω] : Prop where
  exists_root : ∀ x : Ω, ∃ y : Ω, y ^ p = x

instance instHasPthRootsOfIsAlgClosed (p : ℕ) [hp : Fact p.Prime] (Ω : Type u) [Field Ω]
    [IsAlgClosed Ω] : HasPthRoots p Ω :=
  ⟨fun x => IsAlgClosed.exists_pow_nat_eq x hp.out.pos⟩

variable (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

abbrev integers : Type u := w.integer

theorem isIntegers : w.Integers (integers w) := Valuation.integer.integers w

variable {w} in
theorem norm_p_pos [MixedCharValuedField p w] : 0 < w (p : Ω) := pos_iff_ne_zero.2 (MixedCharValuedField.wp_ne)

variable {w} in
theorem dvd_iff {x y : integers w} : y ∣ x ↔ w (x : Ω) ≤ w (y : Ω) := (isIntegers w).dvd_iff_le

variable {w} in
theorem mem_span_p_pow {x : integers w} (n : ℕ) :
    x ∈ (Ideal.span {(p : integers w)}) ^ n ↔ w (x : Ω) ≤ w (p : Ω) ^ n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, dvd_iff]
  simp

variable {w} in
theorem mem_span_p {x : integers w} : x ∈ Ideal.span {(p : integers w)} ↔ w (x : Ω) ≤ w (p : Ω) := by
  simpa using mem_span_p_pow (w := w) p (x := x) 1

instance instFactNotIsUnitNatCastIntegers [MixedCharValuedField p w] : Fact (¬ IsUnit (p : integers w)) :=
  ⟨fun h => by
    have h1 := (isIntegers w).isUnit_iff_valuation_eq_one.1 h
    have h2 : w (p : Ω) = 1 := by simpa using h1
    exact (ne_of_lt (MixedCharValuedField.wp_lt (p := p) (w := w))) h2⟩

instance instFactNeValuationOne [MixedCharValuedField p w] : Fact (w (p : Ω) ≠ 1) :=
  ⟨ne_of_lt MixedCharValuedField.wp_lt⟩

instance instIsAdicCompleteSpanNatCastIntegers [MixedCharValuedField p w] :
    IsAdicComplete (Ideal.span {(p : integers w)}) (integers w) where
  haus' x hx := by
    have h0 : ∀ n : ℕ, w (x : Ω) ≤ w (p : Ω) ^ n := fun n => by
      have := hx n
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top] at this
      exact (mem_span_p_pow p n).1 this
    by_contra hne
    have hpos : 0 < w (x : Ω) := pos_iff_ne_zero.2 (by simpa using hne)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (MixedCharValuedField.wp_lt (p := p) (w := w))
    exact absurd (h0 n) (not_le.2 hn)
  prec' f hf := by
    have hf' : ∀ {m n : ℕ}, m ≤ n → w ((f m : Ω) - f n) ≤ w (p : Ω) ^ m := fun {m n} hmn => by
      have := hf hmn
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this
      simpa using (mem_span_p_pow p m).1 this
    have hle1 : w (p : Ω) ≤ 1 := le_of_lt (MixedCharValuedField.wp_lt (p := p) (w := w))
    obtain ⟨b, hb⟩ := MixedCharValuedField.complete (p := p) (w := w) (fun n => (f n : Ω)) (fun ε hε => by
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (MixedCharValuedField.wp_lt (p := p) (w := w))
      refine ⟨N, fun m hm n hn => ?_⟩
      rcases le_total m n with h | h
      · exact lt_of_le_of_lt ((hf' h).trans (pow_le_pow_of_le_one zero_le hle1 hm)) hN
      · rw [Valuation.map_sub_swap]
        exact lt_of_le_of_lt ((hf' h).trans (pow_le_pow_of_le_one zero_le hle1 hn)) hN)
    have key : ∀ n : ℕ, w ((f n : Ω) - b) ≤ w (p : Ω) ^ n := fun n => by
      obtain ⟨N, hN⟩ := hb (w (p : Ω) ^ n) (pow_pos (norm_p_pos p) n)
      have h1 := hN (max n N) (le_max_right _ _)
      have h2 := hf' (le_max_left n N)
      have : (f n : Ω) - b = ((f n : Ω) - f (max n N)) + ((f (max n N) : Ω) - b) := by ring
      rw [this]
      exact (w.map_add _ _).trans (max_le h2 h1.le)
    have hbO : w b ≤ 1 := by
      have : b = (f 0 : Ω) - ((f 0 : Ω) - b) := by ring
      rw [this]
      exact (w.map_sub _ _).trans (max_le (f 0).2 (by simpa using key 0))
    refine ⟨⟨b, hbO⟩, fun n => ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, mem_span_p_pow]
    simpa using key n

variable [Fact p.Prime] [MixedCharValuedField p w]

abbrev tiltIntegers : Type u := PreTilt (integers w) p

noncomputable abbrev tiltValuation : Valuation (tiltIntegers p w) ℝ≥0 := PreTilt.val Ω w (integers w) (isIntegers w) p

noncomputable abbrev untiltIntegers : tiltIntegers p w →* integers w := PreTilt.untilt

noncomputable def untilt : tiltIntegers p w →* Ω := (w.integer.subtype : integers w →* Ω).comp (untiltIntegers p w)

theorem untilt_apply (z : tiltIntegers p w) : untilt p w z = ((untiltIntegers p w z : integers w) : Ω) := rfl

theorem valuation_untilt_le_one (z : tiltIntegers p w) : w (untilt p w z) ≤ 1 := (untiltIntegers p w z).2

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting
