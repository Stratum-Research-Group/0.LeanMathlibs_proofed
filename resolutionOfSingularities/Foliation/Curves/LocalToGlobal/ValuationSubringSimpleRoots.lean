import Mathlib
import Foliation.Algebra.HenselianValuationRing

open Polynomial IsLocalRing

universe u

namespace Foliation.Curves.LocalToGlobal

section Val

variable {E : Type*} [Field E] (V : ValuationSubring E)

theorem ne_zero_of_valuation_eq_one {x : E} (h : V.valuation x = 1) : x ≠ 0 := by
  rintro rfl; rw [_root_.map_zero] at h; exact zero_ne_one h

theorem valueGroup_eq_one_of_mul_eq_one {a b : V.ValueGroup} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : a = 1 := by
  refine le_antisymm ha (not_lt.1 fun hlt => ?_)
  have : a * b < 1 := mul_lt_one_of_lt_of_le hlt hb
  rw [h] at this; exact lt_irrefl _ this

theorem valuation_le_one_iff_mem (x : E) : V.valuation x ≤ 1 ↔ x ∈ V := V.valuation_le_one_iff x

theorem valuation_natCast_le_one (n : ℕ) : V.valuation (n : E) ≤ 1 := by
  rw [Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem]; exact natCast_mem V n

theorem valuation_eval_le_one (p : E[X]) (hp : ∀ i, V.valuation (p.coeff i) ≤ 1) {x : E}
    (hx : V.valuation x ≤ 1) : V.valuation (p.eval x) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine V.valuation.map_sum_le fun i _ => ?_
  rw [_root_.map_mul, _root_.map_pow]
  exact mul_le_one' (hp i) (pow_le_one' hx i)

theorem exists_map_subtype_eq_of_coeff_mem (p : E[X]) (hp : ∀ i, p.coeff i ∈ V) : ∃ q : V[X], q.map V.subtype = p :=
  (lifts_iff_coeff_lifts p).2 fun n => ⟨⟨p.coeff n, hp n⟩, rfl⟩

theorem eval_map_subtype_coe (q : V[X]) (x : V) : (q.map V.subtype).eval (x : E) = ((q.eval x : V) : E) := by
  rw [eval_map, show (x : E) = V.subtype x from rfl, eval₂_at_apply]; rfl

theorem isUnit_iff_valuation_eq_one (x : V) : IsUnit x ↔ V.valuation (x : E) = 1 := V.valuation_eq_one_iff x

theorem mem_of_isRoot_of_monic_of_coeff_mem (p : E[X]) (hm : p.Monic) (hp : ∀ i, p.coeff i ∈ V) {r : E} (hr : p.IsRoot r) : r ∈ V := by
  obtain ⟨q, hq⟩ := Foliation.Curves.LocalToGlobal.exists_map_subtype_eq_of_coeff_mem V p hp
  have hqm : q.Monic := by
    rw [Monic, leadingCoeff] at hm ⊢
    have : (q.map V.subtype).natDegree = q.natDegree := natDegree_map_eq_of_injective V.subtype_injective q
    apply V.subtype_injective
    rw [← coeff_map, ← this, hq, hm]; rfl
  have hint : IsIntegral V r := ⟨q, hqm, by
    rw [← hr.eq_zero, ← hq, eval_map]; rfl⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  rw [← hy]; exact y.2

theorem eq_of_isRoot_of_valuation_derivative_eq_one_of_valuation_sub_lt_one (p : E[X]) (hp : ∀ i, p.coeff i ∈ V) {a b : E} (ha : a ∈ V) (hb : b ∈ V)
    (hpa : p.IsRoot a) (hpb : p.IsRoot b) (hd : V.valuation (p.derivative.eval a) = 1)
    (hab : V.valuation (a - b) < 1) : a = b := by
  obtain ⟨q, hq⟩ := Foliation.Curves.LocalToGlobal.exists_map_subtype_eq_of_coeff_mem V p hp
  have hev : ∀ (r : V[X]) (x : V), (r.map V.subtype).eval (x : E) = ((r.eval x : V) : E) := Foliation.Curves.LocalToGlobal.eval_map_subtype_coe V
  have h1 : q.eval ⟨a, ha⟩ = 0 := by
    apply V.subtype_injective; rw [_root_.map_zero]; show ((q.eval ⟨a, ha⟩ : V) : E) = 0
    rw [← hev, hq]; exact hpa
  have h2 : q.eval ⟨b, hb⟩ = 0 := by
    apply V.subtype_injective; rw [_root_.map_zero]; show ((q.eval ⟨b, hb⟩ : V) : E) = 0
    rw [← hev, hq]; exact hpb
  have h3 : ¬ IsUnit ((⟨a, ha⟩ : V) - ⟨b, hb⟩) := by
    rw [Foliation.Curves.LocalToGlobal.isUnit_iff_valuation_eq_one]; exact hab.ne
  have h4 : IsUnit (q.derivative.eval ⟨a, ha⟩) := by
    rw [Foliation.Curves.LocalToGlobal.isUnit_iff_valuation_eq_one, ← hev, ← derivative_map, hq]; exact hd
  have := IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub h1 h2 h3 h4
  exact congrArg Subtype.val this

theorem valuation_sub_eq_one_of_isRoot_of_ne (p : E[X]) (hp : ∀ i, p.coeff i ∈ V) {a b : E} (ha : a ∈ V) (hb : b ∈ V)
    (hpa : p.IsRoot a) (hpb : p.IsRoot b) (hd : V.valuation (p.derivative.eval a) = 1) (hne : a ≠ b) :
    V.valuation (a - b) = 1 :=
  le_antisymm ((Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 (sub_mem ha hb))
    (not_lt.1 fun hlt => hne (Foliation.Curves.LocalToGlobal.eq_of_isRoot_of_valuation_derivative_eq_one_of_valuation_sub_lt_one V p hp ha hb hpa hpb hd hlt))

theorem valuation_eval_sub_eval_le (p : E[X]) (hp : ∀ i, p.coeff i ∈ V) {a y : E} (ha : a ∈ V) (hy : y ∈ V) :
    V.valuation (p.eval y - p.eval a) ≤ V.valuation (y - a) := by
  obtain ⟨q, hq⟩ := Foliation.Curves.LocalToGlobal.exists_map_subtype_eq_of_coeff_mem V p hp
  obtain ⟨t, ht⟩ := sub_dvd_eval_sub (⟨y, hy⟩ : V) ⟨a, ha⟩ q
  have e : p.eval y - p.eval a = (y - a) * (t : E) := by
    rw [← hq, Foliation.Curves.LocalToGlobal.eval_map_subtype_coe V q ⟨y, hy⟩, Foliation.Curves.LocalToGlobal.eval_map_subtype_coe V q ⟨a, ha⟩]
    have := congrArg (fun z : V => (z : E)) ht
    simpa using this
  rw [e, _root_.map_mul]
  exact mul_le_of_le_one_right' ((Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 t.2)

end Val

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (V : ValuationSubring E)

def unitDenominatorSubalgebra (S : Subalgebra k E) (η : E) : Subalgebra k E where
  carrier := {x | ∃ P Q : Polynomial S, V.valuation (aeval η Q) = 1 ∧ x = aeval η P / aeval η Q}
  mul_mem' := by
    rintro _ _ ⟨P1, Q1, h1, rfl⟩ ⟨P2, Q2, h2, rfl⟩
    refine ⟨P1 * P2, Q1 * Q2, by simp [h1, h2], by simp [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨P1, Q1, h1, rfl⟩ ⟨P2, Q2, h2, rfl⟩
    have h1' := Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V h1
    have h2' := Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V h2
    refine ⟨P1 * Q2 + P2 * Q1, Q1 * Q2, by simp [h1, h2], ?_⟩
    simp only [_root_.map_add, _root_.map_mul]
    rw [div_add_div _ _ h1' h2', mul_comm (aeval η Q1) (aeval η P2)]
  algebraMap_mem' c := ⟨C (algebraMap k S c), 1, by simp, by simp⟩

variable {V}

theorem mem_unitDenominatorSubalgebra {S : Subalgebra k E} {η x : E} :
    x ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η ↔ ∃ P Q : Polynomial S, V.valuation (aeval η Q) = 1 ∧ x = aeval η P / aeval η Q := Iff.rfl

theorem aeval_mem_unitDenominatorSubalgebra (S : Subalgebra k E) (η : E) (P : Polynomial S) : aeval η P ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η :=
  ⟨P, 1, by simp, by simp⟩

theorem subset_unitDenominatorSubalgebra (S : Subalgebra k E) (η : E) : (S : Set E) ⊆ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η := fun s hs =>
  ⟨C ⟨s, hs⟩, 1, by simp, by simp⟩

theorem self_mem_unitDenominatorSubalgebra (S : Subalgebra k E) (η : E) : η ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η := ⟨X, 1, by simp, by simp⟩

theorem inv_mem_unitDenominatorSubalgebra {S : Subalgebra k E} {η y : E} (hy : y ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η) (h1 : V.valuation y = 1) :
    y⁻¹ ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η := by
  obtain ⟨P, Q, hQ, rfl⟩ := hy
  have hP : V.valuation (aeval η P) = 1 := by rw [map_div₀, hQ, div_one] at h1; exact h1
  exact ⟨Q, P, hP, by rw [inv_div]⟩

theorem aeval_mem_subalgebra_of_subset (A : Subalgebra k E) {S : Subalgebra k E} (hSA : ∀ s ∈ S, s ∈ A) {x : E}
    (hx : x ∈ A) (P : Polynomial S) : aeval x P ∈ A := by
  rw [aeval_eq_sum_range]
  refine Subalgebra.sum_mem _ fun i _ => ?_
  rw [Subalgebra.smul_def]
  exact A.mul_mem (hSA _ (P.coeff i).2) (A.pow_mem hx i)

theorem unitDenominatorSubalgebra_le {S : Subalgebra k E} {η η' : E} (h : η ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η') : Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η ≤ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η' := by
  rintro _ ⟨P, Q, hQ, rfl⟩
  have hA := Foliation.Curves.LocalToGlobal.aeval_mem_subalgebra_of_subset (Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η') (fun s hs => Foliation.Curves.LocalToGlobal.subset_unitDenominatorSubalgebra S η' hs) h
  rw [div_eq_mul_inv]
  exact mul_mem (hA P) (Foliation.Curves.LocalToGlobal.inv_mem_unitDenominatorSubalgebra (hA Q) hQ)

theorem aeval_mem_valuationSubring {S : Subalgebra k E} (hS : ∀ s ∈ S, s ∈ V) {x : E} (hx : x ∈ V) (P : Polynomial S) :
    aeval x P ∈ V := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (hS _ (P.coeff i).2) (pow_mem hx i)

theorem mem_valuationSubring_of_mem_unitDenominatorSubalgebra {S : Subalgebra k E} (hS : ∀ s ∈ S, s ∈ V) {η x : E} (hη : η ∈ V)
    (hx : x ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η) : x ∈ V := by
  obtain ⟨P, Q, hQ, rfl⟩ := hx
  rw [← Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem, map_div₀, hQ, div_one, Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem]
  exact Foliation.Curves.LocalToGlobal.aeval_mem_valuationSubring hS hη P

theorem coeff_map_algebraMap_mem_valuationSubring {S : Subalgebra k E} (hS : ∀ s ∈ S, s ∈ V) (P : Polynomial S) (i : ℕ) :
    (P.map (algebraMap S E)).coeff i ∈ V := by
  rw [coeff_map]; exact hS _ (P.coeff i).2

theorem isRoot_map_algebraMap_iff_aeval_eq_zero {S : Subalgebra k E} (P : Polynomial S) (x : E) :
    (P.map (algebraMap S E)).IsRoot x ↔ aeval x P = 0 := by
  rw [IsRoot, eval_map_algebraMap]

theorem mem_valuationSubring_of_aeval_eq_zero_of_monic {S : Subalgebra k E} (hS : ∀ s ∈ S, s ∈ V) {G : Polynomial S} (hG : G.Monic) {x : E}
    (hx : aeval x G = 0) : x ∈ V :=
  Foliation.Curves.LocalToGlobal.mem_of_isRoot_of_monic_of_coeff_mem V _ (hG.map _) (Foliation.Curves.LocalToGlobal.coeff_map_algebraMap_mem_valuationSubring hS G) ((Foliation.Curves.LocalToGlobal.isRoot_map_algebraMap_iff_aeval_eq_zero G x).2 hx)

variable (V)

def IsIntegralWithUnitMinpolyDerivative (S : Subalgebra k E) (η : E) : Prop :=
  IsIntegral S η ∧ V.valuation (aeval η (derivative (minpoly S η))) = 1

variable {V}

theorem IsIntegralWithUnitMinpolyDerivative.mem {S : Subalgebra k E} (hS : ∀ s ∈ S, s ∈ V) {η : E} (h : Foliation.Curves.LocalToGlobal.IsIntegralWithUnitMinpolyDerivative V S η) : η ∈ V :=
  Foliation.Curves.LocalToGlobal.mem_valuationSubring_of_aeval_eq_zero_of_monic hS (minpoly.monic h.1) (minpoly.aeval S η)

theorem isIntegralWithUnitMinpolyDerivative_of_monic {S : Subalgebra k E} (hS : ∀ s ∈ S, s ∈ V) [IsIntegrallyClosed S] {G : Polynomial S}
    (hG : G.Monic) {η : E} (hGr : aeval η G = 0) (hd : V.valuation (aeval η (derivative G)) = 1) : Foliation.Curves.LocalToGlobal.IsIntegralWithUnitMinpolyDerivative V S η := by
  have hint : IsIntegral S η := ⟨G, hG, by rw [← aeval_def]; exact hGr⟩
  have hηV : η ∈ V := Foliation.Curves.LocalToGlobal.mem_valuationSubring_of_aeval_eq_zero_of_monic hS hG hGr
  obtain ⟨h, hh⟩ := minpoly.isIntegrallyClosed_dvd hint hGr
  refine ⟨hint, ?_⟩
  have e : aeval η (derivative G) = aeval η (derivative (minpoly S η)) * aeval η h := by
    rw [hh, derivative_mul, _root_.map_add, _root_.map_mul, _root_.map_mul, minpoly.aeval, zero_mul, add_zero]
  rw [e, _root_.map_mul] at hd
  exact Foliation.Curves.LocalToGlobal.valueGroup_eq_one_of_mul_eq_one V ((Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 (Foliation.Curves.LocalToGlobal.aeval_mem_valuationSubring hS hηV _))
    ((Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 (Foliation.Curves.LocalToGlobal.aeval_mem_valuationSubring hS hηV _)) hd

theorem isIntegralWithUnitMinpolyDerivative_of_mem {S : Subalgebra k E} (hS : ∀ s ∈ S, s ∈ V) [IsIntegrallyClosed S] {s : E} (hs : s ∈ S) :
    Foliation.Curves.LocalToGlobal.IsIntegralWithUnitMinpolyDerivative V S s :=
  Foliation.Curves.LocalToGlobal.isIntegralWithUnitMinpolyDerivative_of_monic hS (monic_X_sub_C (⟨s, hs⟩ : S)) (by simp) (by simp)

end Foliation.Curves.LocalToGlobal
