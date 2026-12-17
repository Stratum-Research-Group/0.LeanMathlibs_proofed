import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.Tilt.SharpMap
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting

variable {p : ℕ} {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} [Fact p.Prime] [MixedCharValuedField p w]

theorem norm_root_le_iff (n : ℕ) (x y : tiltIntegers p w) :
    w (pthRoot n x : Ω) ≤ w (pthRoot n y : Ω) ↔ tiltValuation p w x ≤ tiltValuation p w y := by
  rw [← valuation_root_pow n x, ← valuation_root_pow n y]
  exact (pow_le_pow_iff_left₀ zero_le zero_le (p_pow_ne_zero n)).symm

theorem root_ne_zero (n : ℕ) {y : tiltIntegers p w} (hy : y ≠ 0) : pthRoot n y ≠ 0 := fun h => by
  have h1 := valuation_root_pow n y
  rw [h] at h1
  simp only [ZeroMemClass.coe_zero, map_zero, zero_pow (p_pow_ne_zero n)] at h1
  exact hy (tiltValuation_eq_zero.1 h1.symm)

theorem dvd_of_valuation_le {x y : tiltIntegers p w} (h : tiltValuation p w x ≤ tiltValuation p w y) : y ∣ x := by
  by_cases hy : y = 0
  · subst hy
    rw [map_zero, nonpos_iff_eq_zero, tiltValuation_eq_zero] at h
    rw [h]
  have hq : ∀ n, ∃ q : integers w, pthRoot n x = pthRoot n y * q := fun n => dvd_iff.2 ((norm_root_le_iff n x y).2 h)
  choose q hq using hq
  have hc : ∀ n, q (n + 1) ^ p = q n := fun n => by
    apply mul_left_cancel₀ (root_ne_zero n hy)
    rw [← hq n, ← root_succ_pow n y, ← mul_pow, ← hq (n + 1), root_succ_pow]
  refine ⟨ofPthRootSeq q hc, ext_root fun n => ?_⟩
  rw [root_mul, root_ofSeq, hq n]

theorem span_p_le {π : integers w} (h : w (p : Ω) ≤ w (π : Ω)) :
    Ideal.span {(p : integers w)} ≤ Ideal.span {π} := by
  rw [Ideal.span_singleton_le_span_singleton, dvd_iff]
  simpa using h

noncomputable def reduction (π : integers w) (h : w (p : Ω) ≤ w (π : Ω)) (n : ℕ) :
    tiltIntegers p w →+* integers w ⧸ Ideal.span {π} :=
  (Ideal.Quotient.factor (span_p_le h)).comp (PreTilt.coeff n)

theorem reduction_apply (π : integers w) (h : w (p : Ω) ≤ w (π : Ω)) (n : ℕ) (z : tiltIntegers p w) :
    reduction π h n z = Ideal.Quotient.mk _ (pthRoot n z) := by
  rw [reduction, RingHom.comp_apply, ← mk_root, Ideal.Quotient.factor_mk]

theorem reduction_eq_zero_iff (π : integers w) (h : w (p : Ω) ≤ w (π : Ω)) (n : ℕ) (z : tiltIntegers p w) :
    reduction π h n z = 0 ↔ tiltValuation p w z ≤ w (π : Ω) ^ p ^ n := by
  rw [reduction_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, dvd_iff, ← valuation_root_pow n z]
  exact (pow_le_pow_iff_left₀ zero_le zero_le (p_pow_ne_zero n)).symm

section
variable [HasPthRoots p Ω]

theorem exists_root_in_integers (x : integers w) : ∃ y : integers w, y ^ p = x := by
  obtain ⟨y, hy⟩ := HasPthRoots.exists_root (p := p) (x : Ω)
  have h : w y ^ p ≤ 1 := by rw [← map_pow, hy]; exact x.2
  exact ⟨⟨y, (pow_le_one_iff_of_nonneg zero_le (Fact.out : p.Prime).ne_zero).1 h⟩, Subtype.ext hy⟩

theorem frobenius_quotient_p_surjective : Function.Surjective (frobenius (ModP (integers w) p) p) := fun x => by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := exists_root_in_integers (p := p) a
  exact ⟨Ideal.Quotient.mk _ b, by rw [frobenius_def, map_pow]⟩

theorem coeff_surjective (n : ℕ) :
    Function.Surjective (PreTilt.coeff n : tiltIntegers p w →+* ModP (integers w) p) :=
  Perfection.coeff_surjective frobenius_quotient_p_surjective n

theorem reduction_surjective (π : integers w) (h : w (p : Ω) ≤ w (π : Ω)) (n : ℕ) :
    Function.Surjective (reduction π h n) :=
  (Ideal.Quotient.factor_surjective (span_p_le h)).comp (coeff_surjective n)

variable (p) in
noncomputable def pthRootSeq (x : integers w) : ℕ → integers w
  | 0 => x
  | n + 1 => (exists_root_in_integers (p := p) (pthRootSeq x n)).choose

theorem rootSeq_succ_pow (x : integers w) (n : ℕ) : pthRootSeq p x (n + 1) ^ p = pthRootSeq p x n :=
  (exists_root_in_integers (p := p) (pthRootSeq p x n)).choose_spec

variable (p) in
noncomputable def tiltField (x : integers w) : tiltIntegers p w := ofPthRootSeq (pthRootSeq p x) (rootSeq_succ_pow x)

@[simp] theorem sharpIntegers_flat (x : integers w) : untiltIntegers p w (tiltField p x) = x := sharpInteger_ofSeq _ _

@[simp] theorem valuation_flat (x : integers w) : tiltValuation p w (tiltField p x) = w (x : Ω) := by
  rw [← valuation_sharpInteger, sharpIntegers_flat]

theorem exists_untilt_eq {x : Ω} (hx : w x ≤ 1) : ∃ z : tiltIntegers p w, untilt p w z = x :=
  ⟨tiltField p ⟨x, hx⟩, by rw [untilt_apply, sharpIntegers_flat]⟩

end

section
variable (p w) [HasPthRoots 2 Ω]

theorem exists_sqrtP : ∃ π : integers w, π ^ 2 = (p : integers w) := by
  obtain ⟨y, hy⟩ := HasPthRoots.exists_root (p := 2) ((p : integers w) : Ω)
  have h : w y ^ 2 ≤ 1 := by rw [← map_pow, hy]; exact (p : integers w).2
  exact ⟨⟨y, (pow_le_one_iff_of_nonneg zero_le two_ne_zero).1 h⟩, Subtype.ext hy⟩

noncomputable def sqrtP : integers w := (exists_sqrtP p w).choose

theorem sqrtP_sq : sqrtP p w ^ 2 = (p : integers w) := (exists_sqrtP p w).choose_spec

variable [HasPthRoots p Ω]

noncomputable def sqrtPseudoUniformizer : tiltIntegers p w := tiltField p (sqrtP p w)

noncomputable def pseudoUniformizer : tiltIntegers p w := sqrtPseudoUniformizer p w ^ 2

theorem sqrtPseudoUniformizer_sq : sqrtPseudoUniformizer p w ^ 2 = pseudoUniformizer p w := rfl

@[simp] theorem sharpIntegers_sqrtPseudoUniformizer : untiltIntegers p w (sqrtPseudoUniformizer p w) = sqrtP p w := sharpIntegers_flat _

@[simp] theorem sharpIntegers_pseudoUniformizer : untiltIntegers p w (pseudoUniformizer p w) = (p : integers w) := by
  rw [pseudoUniformizer, map_pow, sharpIntegers_sqrtPseudoUniformizer, sqrtP_sq]

@[simp] theorem untilt_pseudoUniformizer : untilt p w (pseudoUniformizer p w) = (p : Ω) := by
  rw [untilt_apply, sharpIntegers_pseudoUniformizer]; simp

end

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting
