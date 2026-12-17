import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.Tilt.MixedCharValuedField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting

variable {p : ℕ} {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} [Fact p.Prime] [MixedCharValuedField p w]

noncomputable def tiltPthRoot (n : ℕ) (z : tiltIntegers p w) : tiltIntegers p w := ((frobeniusEquiv (tiltIntegers p w) p).symm^[n]) z

@[simp] theorem rootComponent_zero (z : tiltIntegers p w) : tiltPthRoot 0 z = z := rfl

theorem rootComponent_pow (n : ℕ) (z : tiltIntegers p w) : tiltPthRoot n z ^ p ^ n = z :=
  iterate_frobeniusEquiv_symm_pow_p_pow _ _ z n

theorem rootComponent_succ_pow (n : ℕ) (z : tiltIntegers p w) : tiltPthRoot (n + 1) z ^ p = tiltPthRoot n z := by
  rw [tiltPthRoot, Function.iterate_succ_apply', frobeniusEquiv_symm_pow_p]; rfl

theorem rootComponent_rootComponent (m n : ℕ) (z : tiltIntegers p w) : tiltPthRoot m (tiltPthRoot n z) = tiltPthRoot (m + n) z := by
  rw [tiltPthRoot, tiltPthRoot, tiltPthRoot, Function.iterate_add_apply]

theorem coeff_rootComponent (m n : ℕ) (z : tiltIntegers p w) :
    PreTilt.coeff m (tiltPthRoot n z) = PreTilt.coeff (m + n) z :=
  PreTilt.coeff_iterate_frobeniusEquiv_symm m n z

theorem rootComponent_mul (n : ℕ) (x y : tiltIntegers p w) : tiltPthRoot n (x * y) = tiltPthRoot n x * tiltPthRoot n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tiltPthRoot, Function.iterate_succ_apply'] at ih ⊢
    rw [ih, map_mul]

theorem rootComponent_add (n : ℕ) (x y : tiltIntegers p w) : tiltPthRoot n (x + y) = tiltPthRoot n x + tiltPthRoot n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tiltPthRoot, Function.iterate_succ_apply'] at ih ⊢
    rw [ih, map_add]

noncomputable def pthRoot (n : ℕ) (z : tiltIntegers p w) : integers w := untiltIntegers p w (tiltPthRoot n z)

@[simp] theorem root_zero (z : tiltIntegers p w) : pthRoot 0 z = untiltIntegers p w z := rfl

theorem root_pow (n : ℕ) (z : tiltIntegers p w) : pthRoot n z ^ p ^ n = untiltIntegers p w z := by
  rw [pthRoot, ← map_pow, rootComponent_pow]

theorem root_succ_pow (n : ℕ) (z : tiltIntegers p w) : pthRoot (n + 1) z ^ p = pthRoot n z := by
  rw [pthRoot, ← map_pow, rootComponent_succ_pow]; rfl

theorem root_mul (n : ℕ) (x y : tiltIntegers p w) : pthRoot n (x * y) = pthRoot n x * pthRoot n y := by
  rw [pthRoot, rootComponent_mul, map_mul]; rfl

theorem mk_root (n : ℕ) (z : tiltIntegers p w) :
    Ideal.Quotient.mk (Ideal.span {(p : integers w)}) (pthRoot n z) = PreTilt.coeff n z := by
  rw [pthRoot, PreTilt.mk_untilt_eq_coeff_zero, coeff_rootComponent, zero_add]

theorem mk_sharpIntegers (z : tiltIntegers p w) :
    Ideal.Quotient.mk (Ideal.span {(p : integers w)}) (untiltIntegers p w z) = PreTilt.coeff 0 z :=
  PreTilt.mk_untilt_eq_coeff_zero z

@[simp] theorem sharpInteger_zero : untiltIntegers p w 0 = 0 := Perfection.teichmuller_zero

@[simp] theorem untilt_zero : untilt p w 0 = 0 := by rw [untilt_apply, sharpInteger_zero]; rfl

theorem sharpInteger_add_mem (x y : tiltIntegers p w) :
    untiltIntegers p w (x + y) - (untiltIntegers p w x + untiltIntegers p w y) ∈ Ideal.span {(p : integers w)} := by
  rw [← Ideal.Quotient.eq, mk_sharpIntegers, (Ideal.Quotient.mk _).map_add, mk_sharpIntegers, mk_sharpIntegers, map_add]

theorem valuation_untilt_add_sub_le (x y : tiltIntegers p w) :
    w (untilt p w (x + y) - (untilt p w x + untilt p w y)) ≤ w (p : Ω) := by
  simpa [untilt_apply] using (mem_span_p p).1 (sharpInteger_add_mem x y)

theorem root_add_le (n : ℕ) (x y : tiltIntegers p w) :
    w ((pthRoot n (x + y) : Ω) - ((pthRoot n x : Ω) + (pthRoot n y : Ω))) ≤ w (p : Ω) := by
  have := valuation_untilt_add_sub_le (tiltPthRoot n x) (tiltPthRoot n y)
  rwa [← rootComponent_add] at this

theorem valuation_untilt (z : tiltIntegers p w) : w (untilt p w z) = tiltValuation p w z := by
  by_cases hz : z = 0
  · subst hz; simp
  obtain ⟨n, hn⟩ : ∃ n, PreTilt.coeff n z ≠ 0 := not_forall.1 fun h => hz <| Perfection.ext h
  have h1 : tiltValuation p w z = ModP.preVal Ω w (integers w) p (PreTilt.coeff n z) ^ p ^ n :=
    PreTilt.valAux_eq (isIntegers w) hn
  rw [h1, ← mk_root] at *
  rw [ModP.preVal_mk (isIntegers w) hn, untilt_apply, ← root_pow n z]
  simp only [SubmonoidClass.coe_pow, map_pow]
  rfl

theorem valuation_sharpInteger (z : tiltIntegers p w) : w ((untiltIntegers p w z : integers w) : Ω) = tiltValuation p w z := valuation_untilt z

theorem tiltValuation_le_one (z : tiltIntegers p w) : tiltValuation p w z ≤ 1 := by rw [← valuation_untilt]; exact valuation_untilt_le_one p w z

theorem tiltValuation_tiltRoot_pow (n : ℕ) (z : tiltIntegers p w) : tiltValuation p w (tiltPthRoot n z) ^ p ^ n = tiltValuation p w z := by
  rw [← map_pow, rootComponent_pow]

theorem valuation_root_pow (n : ℕ) (z : tiltIntegers p w) : w (pthRoot n z : Ω) ^ p ^ n = tiltValuation p w z := by
  rw [pthRoot, valuation_sharpInteger, tiltValuation_tiltRoot_pow]

theorem p_pow_ne_zero (n : ℕ) : p ^ n ≠ 0 := pow_ne_zero n (Fact.out : p.Prime).ne_zero

theorem coeff_eq_zero_iff (n : ℕ) (z : tiltIntegers p w) :
    PreTilt.coeff n z = 0 ↔ tiltValuation p w z ≤ w (p : Ω) ^ p ^ n := by
  rw [← mk_root, Ideal.Quotient.eq_zero_iff_mem, mem_span_p, ← valuation_root_pow n z]
  exact (pow_le_pow_iff_left₀ (zero_le) (zero_le) (p_pow_ne_zero n)).symm

theorem tiltValuation_eq_zero {z : tiltIntegers p w} : tiltValuation p w z = 0 ↔ z = 0 := PreTilt.map_eq_zero (isIntegers w)

instance instIsDomainTiltIntegers : IsDomain (tiltIntegers p w) := PreTilt.isDomain Ω w (integers w) (isIntegers w) p

noncomputable def ofPthRootSeq (a : ℕ → integers w) (ha : ∀ n, a (n + 1) ^ p = a n) : tiltIntegers p w :=
  ⟨fun n => Ideal.Quotient.mk (Ideal.span {(p : integers w)}) (a n), fun n => by rw [← map_pow, ha]⟩

theorem coeff_ofSeq (a : ℕ → integers w) (ha : ∀ n, a (n + 1) ^ p = a n) (n : ℕ) :
    PreTilt.coeff n (ofPthRootSeq a ha) = Ideal.Quotient.mk (Ideal.span {(p : integers w)}) (a n) := rfl

theorem sequence_pow (a : ℕ → integers w) (ha : ∀ n, a (n + 1) ^ p = a n) (n : ℕ) : a n ^ p ^ n = a 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_mul, ha, ih]

theorem sharpInteger_ofSeq (a : ℕ → integers w) (ha : ∀ n, a (n + 1) ^ p = a n) :
    untiltIntegers p w (ofPthRootSeq a ha) = a 0 :=
  Perfection.teichmuller_spec fun n => ⟨a n, rfl, by rw [sequence_pow a ha]; exact SModEq.rfl⟩

theorem rootComponent_ofSeq (a : ℕ → integers w) (ha : ∀ n, a (n + 1) ^ p = a n) (k : ℕ) :
    tiltPthRoot k (ofPthRootSeq a ha) = ofPthRootSeq (fun n => a (n + k)) (fun n => by rw [add_right_comm, ha]) := by
  refine Perfection.ext fun n => ?_
  exact coeff_rootComponent n k _

theorem root_ofSeq (a : ℕ → integers w) (ha : ∀ n, a (n + 1) ^ p = a n) (k : ℕ) :
    pthRoot k (ofPthRootSeq a ha) = a k := by
  rw [pthRoot, rootComponent_ofSeq, sharpInteger_ofSeq, zero_add]

theorem ext_root {x y : tiltIntegers p w} (h : ∀ n, pthRoot n x = pthRoot n y) : x = y :=
  Perfection.ext fun n => by
    have h1 := mk_root n x
    rw [h n, mk_root] at h1
    exact h1.symm

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting
