import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Span
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.SectionWitness.SectionWitness
section

variable {S S' R : Type*} [CommRing S] [CommRing S'] [CommRing R]

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.SectionWitness (Φ : S →+* S') (κ : S →+* R) (I : Ideal S') (z : R) (s' : S') where
  exponent : ℕ
  numerator : S
  denominator : S
  numeratorValue : R
  denominatorValue : R
  isUnit_denominatorValue : IsUnit denominatorValue
  numerator_sub_mul_mem : Φ numerator - Φ denominator * s' ∈ I
  pow_mul_numeratorValue : z ^ exponent * numeratorValue = κ numerator
  pow_mul_denominatorValue : z ^ exponent * denominatorValue = κ denominator

section
variable (Φ : S →+* S') (κ : S →+* R) (I : Ideal S') (z : R)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.eq_zero_of_pow_mul_eq_zero (hz : ∀ x : R, z * x = 0 → x = 0) (N : ℕ) (x : R) (h : z ^ N * x = 0) : x = 0 := by
  induction N generalizing x with
  | zero => simpa using h
  | succ N ih => exact hz x (ih _ (by rw [← mul_assoc, ← pow_succ]; exact h))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.eq_of_pow_mul_eq (hz : ∀ x : R, z * x = 0 → x = 0) (N : ℕ) (x y : R) (h : z ^ N * x = z ^ N * y) : x = y :=
  sub_eq_zero.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.eq_zero_of_pow_mul_eq_zero z hz N _ (by rw [mul_sub, h, sub_self]))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.apply_eq_of_sub_mem (hker : ∀ s, Φ s ∈ I → κ s = 0) (x y : S) (h : Φ x - Φ y ∈ I) : κ x = κ y := by
  rw [← sub_eq_zero, ← map_sub]
  exact hker _ (by rwa [map_sub])

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.sectionOfWitness (hd : ∀ s', Nonempty (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.SectionWitness Φ κ I z s')) (s' : S') : R :=
  (Classical.choice (hd s')).numeratorValue * ↑(Classical.choice (hd s')).isUnit_denominatorValue.unit⁻¹

variable {Φ κ I z}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.sectionOfWitness_mul (hz : ∀ x : R, z * x = 0 → x = 0) (hker : ∀ s, Φ s ∈ I → κ s = 0)
    (hd : ∀ s', Nonempty (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.SectionWitness Φ κ I z s')) (s' : S') (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.SectionWitness Φ κ I z s') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.sectionOfWitness Φ κ I z hd s' * D.denominatorValue = D.numeratorValue := by
  set d := Classical.choice (hd s') with hdd
  have e1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.sectionOfWitness Φ κ I z hd s' * d.denominatorValue = d.numeratorValue := by
    show d.numeratorValue * ↑d.isUnit_denominatorValue.unit⁻¹ * d.denominatorValue = d.numeratorValue
    rw [mul_assoc]
    nth_rewrite 2 [← d.isUnit_denominatorValue.unit_spec]
    rw [Units.inv_mul, mul_one]
  have e2 : d.numeratorValue * D.denominatorValue = D.numeratorValue * d.denominatorValue := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.eq_of_pow_mul_eq z hz (d.exponent + D.exponent)
    have h1 : z ^ (d.exponent + D.exponent) * (d.numeratorValue * D.denominatorValue) = κ (d.numerator * D.denominator) := by
      rw [map_mul, ← d.pow_mul_numeratorValue, ← D.pow_mul_denominatorValue, pow_add]; ring
    have h2 : z ^ (d.exponent + D.exponent) * (D.numeratorValue * d.denominatorValue) = κ (D.numerator * d.denominator) := by
      rw [map_mul, ← D.pow_mul_numeratorValue, ← d.pow_mul_denominatorValue, pow_add]; ring
    rw [h1, h2]
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.apply_eq_of_sub_mem Φ κ I hker
    have e : Φ (d.numerator * D.denominator) - Φ (D.numerator * d.denominator) =
        (Φ d.numerator - Φ d.denominator * s') * Φ D.denominator - (Φ D.numerator - Φ D.denominator * s') * Φ d.denominator := by
      rw [map_mul, map_mul]; ring
    rw [e]
    exact I.sub_mem (I.mul_mem_right _ d.numerator_sub_mul_mem) (I.mul_mem_right _ D.numerator_sub_mul_mem)
  apply d.isUnit_denominatorValue.mul_right_cancel
  rw [mul_right_comm, e1, e2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.sectionOfWitness_eq (hz : ∀ x : R, z * x = 0 → x = 0) (hker : ∀ s, Φ s ∈ I → κ s = 0)
    (hd : ∀ s', Nonempty (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.SectionWitness Φ κ I z s')) (s' : S') (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.SectionWitness Φ κ I z s') (x : R) (hx : x * D.denominatorValue = D.numeratorValue) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.sectionOfWitness Φ κ I z hd s' = x :=
  D.isUnit_denominatorValue.mul_right_cancel (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.sectionOfWitness_mul hz hker hd s' D, hx])

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.exists_section_of_witness (Φ : S →+* S') (κ : S →+* R) (I : Ideal S') (z : R) (hz : ∀ x : R, z * x = 0 → x = 0)
    (hker : ∀ s, Φ s ∈ I → κ s = 0) (hd : ∀ s', Nonempty (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.SectionWitness Φ κ I z s')) :
    ∃ σ : S' →+* R, (∀ s, σ (Φ s) = κ s) ∧ (∀ s' ∈ I, σ s' = 0) ∧
      ∀ s' (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.SectionWitness Φ κ I z s'), σ s' * D.denominatorValue = D.numeratorValue := by
  let f := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.sectionOfWitness Φ κ I z hd
  have hone : f 1 = 1 :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.sectionOfWitness_eq hz hker hd 1 ⟨0, 1, 1, 1, 1, isUnit_one, by simp, by simp, by simp⟩ 1 (by simp)
  have hzero : f 0 = 0 :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.sectionOfWitness_eq hz hker hd 0 ⟨0, 0, 1, 0, 1, isUnit_one, by simp, by simp, by simp⟩ 0 (by simp)
  have hmul : ∀ x y, f (x * y) = f x * f y := by
    intro x y
    let d := Classical.choice (hd x)
    let e := Classical.choice (hd y)
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.sectionOfWitness_eq hz hker hd (x * y) ⟨d.exponent + e.exponent, d.numerator * e.numerator, d.denominator * e.denominator, d.numeratorValue * e.numeratorValue, d.denominatorValue * e.denominatorValue,
      d.isUnit_denominatorValue.mul e.isUnit_denominatorValue, ?_, ?_, ?_⟩ _ ?_
    · have h : Φ (d.numerator * e.numerator) - Φ (d.denominator * e.denominator) * (x * y) =
          (Φ d.numerator - Φ d.denominator * x) * Φ e.numerator + Φ d.denominator * x * (Φ e.numerator - Φ e.denominator * y) := by
        rw [map_mul, map_mul]; ring
      rw [h]
      exact I.add_mem (I.mul_mem_right _ d.numerator_sub_mul_mem) (I.mul_mem_left _ e.numerator_sub_mul_mem)
    · rw [map_mul, ← d.pow_mul_numeratorValue, ← e.pow_mul_numeratorValue, pow_add]; ring
    · rw [map_mul, ← d.pow_mul_denominatorValue, ← e.pow_mul_denominatorValue, pow_add]; ring
    · show f x * f y * (d.denominatorValue * e.denominatorValue) = d.numeratorValue * e.numeratorValue
      have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.sectionOfWitness_mul hz hker hd x d
      have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.sectionOfWitness_mul hz hker hd y e
      calc f x * f y * (d.denominatorValue * e.denominatorValue) = (f x * d.denominatorValue) * (f y * e.denominatorValue) := by ring
        _ = d.numeratorValue * e.numeratorValue := by rw [h1, h2]
  have hadd : ∀ x y, f (x + y) = f x + f y := by
    intro x y
    let d := Classical.choice (hd x)
    let e := Classical.choice (hd y)
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.sectionOfWitness_eq hz hker hd (x + y) ⟨d.exponent + e.exponent, d.numerator * e.denominator + e.numerator * d.denominator, d.denominator * e.denominator,
      d.numeratorValue * e.denominatorValue + e.numeratorValue * d.denominatorValue, d.denominatorValue * e.denominatorValue, d.isUnit_denominatorValue.mul e.isUnit_denominatorValue, ?_, ?_, ?_⟩ _ ?_
    · have h : Φ (d.numerator * e.denominator + e.numerator * d.denominator) - Φ (d.denominator * e.denominator) * (x + y) =
          (Φ d.numerator - Φ d.denominator * x) * Φ e.denominator + (Φ e.numerator - Φ e.denominator * y) * Φ d.denominator := by
        rw [map_add, map_mul, map_mul, map_mul]; ring
      rw [h]
      exact I.add_mem (I.mul_mem_right _ d.numerator_sub_mul_mem) (I.mul_mem_right _ e.numerator_sub_mul_mem)
    · rw [map_add, map_mul, map_mul, ← d.pow_mul_numeratorValue, ← e.pow_mul_numeratorValue, ← d.pow_mul_denominatorValue, ← e.pow_mul_denominatorValue, pow_add]; ring
    · rw [map_mul, ← d.pow_mul_denominatorValue, ← e.pow_mul_denominatorValue, pow_add]; ring
    · show (f x + f y) * (d.denominatorValue * e.denominatorValue) = d.numeratorValue * e.denominatorValue + e.numeratorValue * d.denominatorValue
      have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.sectionOfWitness_mul hz hker hd x d
      have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.sectionOfWitness_mul hz hker hd y e
      calc (f x + f y) * (d.denominatorValue * e.denominatorValue) = (f x * d.denominatorValue) * e.denominatorValue + (f y * e.denominatorValue) * d.denominatorValue := by ring
        _ = _ := by rw [h1, h2]
  refine ⟨⟨⟨⟨f, hone⟩, hmul⟩, hzero, hadd⟩, fun s => ?_, fun s' hs' => ?_,
    fun s' D => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.sectionOfWitness_mul hz hker hd s' D⟩
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.sectionOfWitness_eq hz hker hd (Φ s) ⟨0, s, 1, κ s, 1, isUnit_one, by simp, by simp, by simp⟩ (κ s) (by simp)
  · refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.sectionOfWitness_eq hz hker hd s' ⟨0, 0, 1, 0, 1, isUnit_one, ?_, by simp, by simp⟩ 0 (by simp)
    simpa using I.neg_mem hs'

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.SectionWitness.SectionWitness
