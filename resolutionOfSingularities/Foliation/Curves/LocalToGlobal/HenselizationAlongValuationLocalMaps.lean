import Foliation.Curves.LocalToGlobal.HenselizationAlongValuation

open Polynomial IsLocalRing

universe u v

namespace Foliation.Curves.LocalToGlobal

variable {k E : Type u} [Field k] [Field E] [Algebra k E] {V : ValuationSubring E}
variable {B : Type v} [CommRing B] [IsLocalRing B]
variable {S : Subalgebra k E} (φ : S →+* B)

noncomputable abbrev mapEval (b : B) (P : Polynomial S) : B := P.eval₂ φ b

variable (V) in

def IsLocalForValuation : Prop := (∀ s : S, V.valuation (s : E) < 1 → φ s ∈ maximalIdeal B) ∧
  (∀ s : S, V.valuation (s : E) = 1 → IsUnit (φ s))

theorem isUnit_iff_not_mem_maximalIdeal_target (x : B) : IsUnit x ↔ x ∉ maximalIdeal B := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]

theorem mapEval_sub_coeff_zero_mem_maximalIdeal {b : B} (hb : b ∈ maximalIdeal B) (P : Polynomial S) :
    mapEval φ b P - φ (P.coeff 0) ∈ maximalIdeal B := by
  obtain ⟨z, hz⟩ := sub_dvd_eval_sub b 0 (P.map φ)
  have e1 : mapEval φ b P = eval b (P.map φ) := by rw [eval_map]
  have e2 : φ (P.coeff 0) = eval 0 (P.map φ) := by
    rw [← coeff_zero_eq_eval_zero, coeff_map]
  rw [e1, e2, hz, sub_zero]
  exact Ideal.mul_mem_right _ _ hb

theorem valuation_aeval_sub_coeff_zero_lt_one (hS : ∀ s ∈ S, s ∈ V) {η : E} (hη : V.valuation η < 1) (P : Polynomial S) :
    V.valuation (aeval η P - ((P.coeff 0 : S) : E)) < 1 := by
  have hc : ∀ i, (P.map (algebraMap S E)).coeff i ∈ V := Foliation.Curves.LocalToGlobal.coeff_map_algebraMap_mem_valuationSubring hS P
  have hle := Foliation.Curves.LocalToGlobal.valuation_eval_sub_eval_le V (P.map (algebraMap S E)) hc (zero_mem V) ((Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).1 hη.le)
  rw [eval_map_algebraMap, ← coeff_zero_eq_eval_zero, coeff_map, sub_zero] at hle
  exact lt_of_le_of_lt hle hη

variable {φ}

theorem isUnit_mapEval_of_valuation_eq_one (hφ : IsLocalForValuation V φ) (hS : ∀ s ∈ S, s ∈ V) {η : E}
    (hη : V.valuation η < 1) {b : B} (hb : b ∈ maximalIdeal B) {P : Polynomial S}
    (hP : V.valuation (aeval η P) = 1) : IsUnit (mapEval φ b P) := by
  have h0 : V.valuation ((P.coeff 0 : S) : E) = 1 := by
    have hd := valuation_aeval_sub_coeff_zero_lt_one hS hη P
    have e : ((P.coeff 0 : S) : E) = aeval η P + -(aeval η P - ((P.coeff 0 : S) : E)) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, hP]; exact hd), hP]
  have hu := hφ.2 _ h0
  rw [isUnit_iff_not_mem_maximalIdeal_target] at hu ⊢
  intro hm
  apply hu
  have := sub_mem hm (mapEval_sub_coeff_zero_mem_maximalIdeal φ hb P)
  rwa [sub_sub_cancel] at this

theorem mapEval_mem_maximalIdeal_of_valuation_lt_one (hφ : IsLocalForValuation V φ) (hS : ∀ s ∈ S, s ∈ V) {η : E}
    (hη : V.valuation η < 1) {b : B} (hb : b ∈ maximalIdeal B) {P : Polynomial S}
    (hP : V.valuation (aeval η P) < 1) : mapEval φ b P ∈ maximalIdeal B := by
  have h0 : V.valuation ((P.coeff 0 : S) : E) < 1 := by
    have hd := valuation_aeval_sub_coeff_zero_lt_one hS hη P
    have e : ((P.coeff 0 : S) : E) = aeval η P + -(aeval η P - ((P.coeff 0 : S) : E)) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hP (by rwa [Valuation.map_neg]))
  have := add_mem (mapEval_sub_coeff_zero_mem_maximalIdeal φ hb P) (hφ.1 _ h0)
  rwa [sub_add_cancel] at this

theorem exists_mapEval_root_in_maximalIdeal [HenselianLocalRing B] (hφ : IsLocalForValuation V φ) (f : Polynomial S)
    (hf : f.Monic) (h0 : V.valuation ((f.coeff 0 : S) : E) < 1) (h1 : V.valuation ((f.coeff 1 : S) : E) = 1) :
    ∃ b, b ∈ maximalIdeal B ∧ mapEval φ b f = 0 := by
  obtain ⟨a, ha, ham⟩ := HenselianLocalRing.is_henselian (f.map φ) (hf.map _) 0
    (by rw [← coeff_zero_eq_eval_zero, coeff_map]; exact hφ.1 _ h0)
    (by rw [← coeff_zero_eq_eval_zero, coeff_derivative, coeff_map]; simpa using hφ.2 _ h1)
  exact ⟨a, by simpa using ham, by rw [mapEval, ← eval_map]; exact ha⟩

theorem mapEval_root_in_maximalIdeal_unique (hφ : IsLocalForValuation V φ) (f : Polynomial S)
    (h1 : V.valuation ((f.coeff 1 : S) : E) = 1) {a a' : B} (ha : a ∈ maximalIdeal B)
    (ha' : a' ∈ maximalIdeal B) (hr : mapEval φ a f = 0) (hr' : mapEval φ a' f = 0) : a = a' := by
  set F := f.map φ
  obtain ⟨c, hc⟩ := binomExpansion F a (a' - a)
  rw [add_sub_cancel] at hc
  have hr0 : F.eval a = 0 := by rw [eval_map]; exact hr
  have hr0' : F.eval a' = 0 := by rw [eval_map]; exact hr'
  have hu0 : IsUnit (F.derivative.eval 0) := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative, coeff_map]; simpa using hφ.2 _ h1
  have hda : F.derivative.eval a - F.derivative.eval 0 ∈ maximalIdeal B := by
    obtain ⟨z, hz⟩ := sub_dvd_eval_sub a 0 F.derivative
    rw [hz, sub_zero]; exact Ideal.mul_mem_right _ _ ha
  have hd : a' - a ∈ maximalIdeal B := sub_mem ha' ha
  have hu : IsUnit (F.derivative.eval a + c * (a' - a)) := by
    rw [isUnit_iff_not_mem_maximalIdeal_target] at hu0 ⊢
    intro hm
    apply hu0
    have e : F.derivative.eval 0 = (F.derivative.eval a + c * (a' - a)) -
        (F.derivative.eval a - F.derivative.eval 0) - c * (a' - a) := by ring
    rw [e]
    exact sub_mem (sub_mem hm hda) (Ideal.mul_mem_left _ _ hd)
  have h2 : (a' - a) * (F.derivative.eval a + c * (a' - a)) = 0 := by
    linear_combination -hc + hr0' - hr0
  have := (hu.mul_left_eq_zero).1 h2
  exact (sub_eq_zero.1 this).symm

theorem IsHenselRootInValuationIdeal.valuation_minpoly_coeff_zero_one (hS : ∀ s ∈ S, s ∈ V) {η : E} (h : IsHenselRootInValuationIdeal V S η) :
    V.valuation (((minpoly S η).coeff 0 : S) : E) < 1 ∧ V.valuation (((minpoly S η).coeff 1 : S) : E) = 1 := by
  set f := minpoly S η
  have hd := valuation_aeval_sub_coeff_zero_lt_one hS h.2 (derivative f)
  rw [coeff_derivative] at hd
  simp only [Nat.cast_zero, zero_add, mul_one] at hd
  have hfd : V.valuation (aeval η (derivative f)) = 1 := h.1.2
  refine ⟨?_, ?_⟩
  · have hd0 := valuation_aeval_sub_coeff_zero_lt_one hS h.2 f
    rw [minpoly.aeval, zero_sub, Valuation.map_neg] at hd0
    exact hd0
  · have e : ((f.coeff 1 : S) : E) = aeval η (derivative f) + -(aeval η (derivative f) - ((f.coeff 1 : S) : E)) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, hfd]; exact hd), hfd]

variable (φ)

noncomputable def henselRootImage (η : E) : B := by
  classical exact if h : ∃ b, b ∈ maximalIdeal B ∧ mapEval φ b (minpoly S η) = 0 then h.choose else 0

variable (V) in

noncomputable def extendAtHenselRoot (η x : E) : B := by
  classical
  exact if h : (∃ P Q : Polynomial S, V.valuation (aeval η Q) = 1 ∧ x = aeval η P / aeval η Q) then
    (mapEval φ (henselRootImage φ η) h.choose * Ring.inverse (mapEval φ (henselRootImage φ η) h.choose_spec.choose)) else 0

def IsRingHomOnExtending (χ : E → B) (A : Set E) : Prop :=
  (∀ x ∈ A, ∀ y ∈ A, χ (x + y) = χ x + χ y) ∧ (∀ x ∈ A, ∀ y ∈ A, χ (x * y) = χ x * χ y) ∧
    ∀ s : S, χ s = φ s

variable {φ}

theorem henselRootImage_spec [HenselianLocalRing B] (hφ : IsLocalForValuation V φ) (hS : ∀ s ∈ S, s ∈ V) {η : E}
    (h : IsHenselRootInValuationIdeal V S η) : henselRootImage φ η ∈ maximalIdeal B ∧ mapEval φ (henselRootImage φ η) (minpoly S η) = 0 := by
  have hex := exists_mapEval_root_in_maximalIdeal hφ (minpoly S η) (minpoly.monic h.1.1) (h.valuation_minpoly_coeff_zero_one hS).1 (h.valuation_minpoly_coeff_zero_one hS).2
  unfold henselRootImage; rw [dif_pos hex]; exact hex.choose_spec

theorem mapEval_mul (b : B) (P Q : Polynomial S) : mapEval φ b (P * Q) = mapEval φ b P * mapEval φ b Q := eval₂_mul _ _
theorem mapEval_add (b : B) (P Q : Polynomial S) : mapEval φ b (P + Q) = mapEval φ b P + mapEval φ b Q := eval₂_add _ _
theorem mapEval_sub (b : B) (P Q : Polynomial S) : mapEval φ b (P - Q) = mapEval φ b P - mapEval φ b Q := eval₂_sub _
theorem mapEval_C (b : B) (s : S) : mapEval φ b (C s) = φ s := eval₂_C _ _
theorem mapEval_one (b : B) : mapEval φ b (1 : Polynomial S) = 1 := eval₂_one _ _

theorem extendAtHenselRoot_eq_of_fraction [HenselianLocalRing B] (hφ : IsLocalForValuation V φ) (hS : ∀ s ∈ S, s ∈ V)
    (hSn : IsIntegrallyClosed S) {η : E} (hη : IsHenselRootInValuationIdeal V S η) {x : E} {P Q : Polynomial S}
    (hQ : V.valuation (aeval η Q) = 1) (hx : x = aeval η P / aeval η Q) :
    extendAtHenselRoot V φ η x = mapEval φ (henselRootImage φ η) P * Ring.inverse (mapEval φ (henselRootImage φ η) Q) := by
  have hex : ∃ P Q : Polynomial S, V.valuation (aeval η Q) = 1 ∧ x = aeval η P / aeval η Q := ⟨P, Q, hQ, hx⟩
  unfold extendAtHenselRoot; rw [dif_pos hex]
  obtain ⟨hQ0, hx0⟩ := hex.choose_spec.choose_spec
  obtain ⟨hbm, hbr⟩ := henselRootImage_spec hφ hS hη
  have e : aeval η P / aeval η Q = aeval η hex.choose / aeval η hex.choose_spec.choose :=
    hx.symm.trans hx0
  rw [div_eq_div_iff (Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V hQ) (Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V hQ0)] at e
  have hcross : aeval η (hex.choose * Q - P * hex.choose_spec.choose) = 0 := by
    rw [_root_.map_sub, _root_.map_mul, _root_.map_mul]; linear_combination -e
  have hker : mapEval φ (henselRootImage φ η) (hex.choose * Q - P * hex.choose_spec.choose) = 0 := by
    obtain ⟨g, hg⟩ := minpoly.isIntegrallyClosed_dvd hη.1.1 hcross
    rw [hg, mapEval_mul, hbr, zero_mul]
  replace hker : mapEval φ (henselRootImage φ η) hex.choose * mapEval φ (henselRootImage φ η) Q -
      mapEval φ (henselRootImage φ η) P * mapEval φ (henselRootImage φ η) hex.choose_spec.choose = 0 := by
    rwa [mapEval_sub, mapEval_mul, mapEval_mul] at hker
  have h1 := Ring.mul_inverse_cancel _ (isUnit_mapEval_of_valuation_eq_one hφ hS hη.2 hbm hQ0)
  have h2 := Ring.mul_inverse_cancel _ (isUnit_mapEval_of_valuation_eq_one hφ hS hη.2 hbm hQ)
  set a0 := mapEval φ (henselRootImage φ η) hex.choose
  set q0 := mapEval φ (henselRootImage φ η) hex.choose_spec.choose
  set a := mapEval φ (henselRootImage φ η) P
  set q := mapEval φ (henselRootImage φ η) Q
  linear_combination (Ring.inverse q * Ring.inverse q0) * hker - (a0 * Ring.inverse q0) * h2 +
    (a * Ring.inverse q) * h1

section
variable [HenselianLocalRing B] (hφ : IsLocalForValuation V φ) (hS : ∀ s ∈ S, s ∈ V)
  (hSn : IsIntegrallyClosed S)
include hφ hS hSn

theorem isRingHomOnExtending_extendAtHenselRoot {η : E} (hη : IsHenselRootInValuationIdeal V S η) : IsRingHomOnExtending φ (extendAtHenselRoot V φ η) (Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η) := by
  obtain ⟨hbm, -⟩ := henselRootImage_spec hφ hS hη
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨P1, Q1, h1, rfl⟩ _ ⟨P2, Q2, h2, rfl⟩
    have h12 : V.valuation (aeval η (Q1 * Q2)) = 1 := by rw [_root_.map_mul, _root_.map_mul, h1, h2, one_mul]
    rw [extendAtHenselRoot_eq_of_fraction hφ hS hSn hη h1 rfl, extendAtHenselRoot_eq_of_fraction hφ hS hSn hη h2 rfl,
      extendAtHenselRoot_eq_of_fraction hφ hS hSn hη (P := P1 * Q2 + P2 * Q1) h12 (by
        simp only [_root_.map_add, _root_.map_mul]
        rw [div_add_div _ _ (Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V h1) (Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V h2), mul_comm (aeval η Q1) (aeval η P2)])]
    have u1 := Ring.mul_inverse_cancel _ (isUnit_mapEval_of_valuation_eq_one hφ hS hη.2 hbm h1)
    have u2 := Ring.mul_inverse_cancel _ (isUnit_mapEval_of_valuation_eq_one hφ hS hη.2 hbm h2)
    have u12 := Ring.mul_inverse_cancel _ (isUnit_mapEval_of_valuation_eq_one hφ hS hη.2 hbm h12)
    rw [mapEval_add, mapEval_mul, mapEval_mul]
    rw [mapEval_mul] at u12 ⊢
    set b := henselRootImage φ η
    set a1 := mapEval φ b P1
    set a2 := mapEval φ b P2
    set q1 := mapEval φ b Q1
    set q2 := mapEval φ b Q2
    set i12 := Ring.inverse (q1 * q2)
    set i1 := Ring.inverse q1
    set i2 := Ring.inverse q2
    linear_combination (-a1 * q2 * i12) * u1 + (a1 * i1) * u12 + (-a2 * q1 * i12) * u2 +
      (a2 * i2) * u12
  · rintro _ ⟨P1, Q1, h1, rfl⟩ _ ⟨P2, Q2, h2, rfl⟩
    have h12 : V.valuation (aeval η (Q1 * Q2)) = 1 := by rw [_root_.map_mul, _root_.map_mul, h1, h2, one_mul]
    rw [extendAtHenselRoot_eq_of_fraction hφ hS hSn hη h1 rfl, extendAtHenselRoot_eq_of_fraction hφ hS hSn hη h2 rfl,
      extendAtHenselRoot_eq_of_fraction hφ hS hSn hη (P := P1 * P2) h12 (by simp only [_root_.map_mul]; rw [div_mul_div_comm])]
    have u1 := Ring.mul_inverse_cancel _ (isUnit_mapEval_of_valuation_eq_one hφ hS hη.2 hbm h1)
    have u2 := Ring.mul_inverse_cancel _ (isUnit_mapEval_of_valuation_eq_one hφ hS hη.2 hbm h2)
    have u12 := Ring.mul_inverse_cancel _ (isUnit_mapEval_of_valuation_eq_one hφ hS hη.2 hbm h12)
    rw [mapEval_mul] at u12 ⊢
    rw [mapEval_mul]
    set b := henselRootImage φ η
    set a1 := mapEval φ b P1
    set a2 := mapEval φ b P2
    set q1 := mapEval φ b Q1
    set q2 := mapEval φ b Q2
    set i12 := Ring.inverse (q1 * q2)
    set i1 := Ring.inverse q1
    set i2 := Ring.inverse q2
    linear_combination (-a1 * a2 * i12 * q1 * i1) * u2 + (-a1 * a2 * i12) * u1 +
      (a1 * a2 * i1 * i2) * u12
  · intro s
    rw [extendAtHenselRoot_eq_of_fraction hφ hS hSn hη (P := C s) (Q := 1) (by simp) (by simp), mapEval_C, mapEval_one,
      Ring.inverse_one, mul_one]

theorem extendAtHenselRoot_mem_maximalIdeal {η x : E} (hη : IsHenselRootInValuationIdeal V S η) (hx : x ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η) (hlt : V.valuation x < 1) :
    extendAtHenselRoot V φ η x ∈ maximalIdeal B := by
  obtain ⟨hbm, -⟩ := henselRootImage_spec hφ hS hη
  obtain ⟨P, Q, hQ, rfl⟩ := hx
  rw [extendAtHenselRoot_eq_of_fraction hφ hS hSn hη hQ rfl]
  refine Ideal.mul_mem_right _ _ (mapEval_mem_maximalIdeal_of_valuation_lt_one hφ hS hη.2 hbm ?_)
  rwa [map_div₀, hQ, div_one] at hlt

end

theorem isRingHomOnExtending_apply_aeval {χ : E → B} {A : Subalgebra k E} (hSA : ∀ s ∈ S, s ∈ A)
    (hχ : IsRingHomOnExtending φ χ A) {x : E} (hx : x ∈ A) (P : Polynomial S) :
    χ (aeval x P) = mapEval φ (χ x) P := by
  refine Polynomial.induction_on P ?_ ?_ ?_
  · intro a
    rw [aeval_C, mapEval_C]
    exact hχ.2.2 a
  · intro p q hp hq
    rw [_root_.map_add, hχ.1 _ (Foliation.Curves.LocalToGlobal.aeval_mem_subalgebra_of_subset A hSA hx p) _ (Foliation.Curves.LocalToGlobal.aeval_mem_subalgebra_of_subset A hSA hx q), hp, hq, mapEval_add]
  · intro n a h
    have e : aeval x (C a * X ^ (n + 1)) = aeval x (C a * X ^ n) * x := by
      simp only [_root_.map_mul, _root_.map_pow, aeval_X, pow_succ, mul_assoc]
    rw [e, hχ.2.1 _ (Foliation.Curves.LocalToGlobal.aeval_mem_subalgebra_of_subset A hSA hx _) _ hx, h]
    simp only [mapEval, eval₂_mul, eval₂_C, eval₂_X_pow, eval₂_X, pow_succ, mul_assoc]

section
variable [HenselianLocalRing B] (hφ : IsLocalForValuation V φ) (hS : ∀ s ∈ S, s ∈ V)
  (hSn : IsIntegrallyClosed S)
include hφ hS hSn

theorem eq_extendAtHenselRoot_of_isRingHomOnExtending {η : E} (hη : IsHenselRootInValuationIdeal V S η) {χ : E → B} (hχ : IsRingHomOnExtending φ χ (Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η))
    (hχη : χ η ∈ maximalIdeal B) : ∀ z ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η, χ z = extendAtHenselRoot V φ η z := by
  obtain ⟨hbm, hbr⟩ := henselRootImage_spec hφ hS hη
  have hSA : ∀ s ∈ S, s ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η := fun s hs => Foliation.Curves.LocalToGlobal.subset_unitDenominatorSubalgebra S η hs
  have hηA := Foliation.Curves.LocalToGlobal.self_mem_unitDenominatorSubalgebra (V := V) S η
  have h0 : χ 0 = 0 := by
    have := hχ.1 0 (zero_mem _) 0 (zero_mem _)
    rw [add_zero] at this
    linear_combination -this
  have hroot : mapEval φ (χ η) (minpoly S η) = 0 := by
    rw [← isRingHomOnExtending_apply_aeval hSA hχ hηA, minpoly.aeval, h0]
  have hb : χ η = henselRootImage φ η := mapEval_root_in_maximalIdeal_unique hφ _ (hη.valuation_minpoly_coeff_zero_one hS).2 hχη hbm hroot hbr
  rintro z ⟨P, Q, hQ, rfl⟩
  rw [extendAtHenselRoot_eq_of_fraction hφ hS hSn hη hQ rfl]
  have e : aeval η P / aeval η Q * aeval η Q = aeval η P :=
    div_mul_cancel₀ _ (Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V hQ)
  have hm := hχ.2.1 _ ⟨P, Q, hQ, rfl⟩ _ (Foliation.Curves.LocalToGlobal.aeval_mem_subalgebra_of_subset _ hSA hηA Q)
  rw [e, isRingHomOnExtending_apply_aeval hSA hχ hηA, isRingHomOnExtending_apply_aeval hSA hχ hηA, hb] at hm
  have u := Ring.mul_inverse_cancel _ (isUnit_mapEval_of_valuation_eq_one hφ hS hη.2 hbm hQ)
  set c := χ (aeval η P / aeval η Q)
  set a := mapEval φ (henselRootImage φ η) P
  set q := mapEval φ (henselRootImage φ η) Q
  linear_combination (-c) * u - Ring.inverse q * hm

theorem extendAtHenselRoot_compat_of_mem_locV {η1 η : E} (h1 : IsHenselRootInValuationIdeal V S η1) (h : IsHenselRootInValuationIdeal V S η) (hm : η1 ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η) :
    ∀ z ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η1, extendAtHenselRoot V φ η z = extendAtHenselRoot V φ η1 z := by
  have hle := Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra_le hm
  have hR := isRingHomOnExtending_extendAtHenselRoot hφ hS hSn h
  exact eq_extendAtHenselRoot_of_isRingHomOnExtending hφ hS hSn h1 (χ := extendAtHenselRoot V φ η)
    ⟨fun x hx y hy => hR.1 x (hle hx) y (hle hy), fun x hx y hy => hR.2.1 x (hle hx) y (hle hy),
      hR.2.2⟩ (extendAtHenselRoot_mem_maximalIdeal hφ hS hSn h hm h1.2)

end

end Foliation.Curves.LocalToGlobal
