import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.ValuationBalls.LimitField
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower

variable {p : ℕ} [Fact p.Prime] {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} [MixedCharValuedField p w]
variable {L : IntermediateField k Ω} {n : ℕ} {τb : Fin n → tiltIntegers p w} {E : ℝ≥0} {Es : ℕ → ℝ≥0}
  {d : ∀ N, Fin n → Derivation k (level L τb N) (level L τb N)} {γ π : tiltIntegers p w}

theorem boundedMonomial_pow (M : ℕ) {q : ℕ} (a : Fin n → Fin q) : monomialBound τb M a ^ p ^ M = inclusionMap p w (∏ i, τb i ^ (a i : ℕ)) := by
  rw [monomialBound, ← map_pow, ← Finset.prod_pow]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, mul_comm, pow_mul, rootComponent_pow]

namespace DerivationData
variable (H : DerivationData L τb E Es d γ π)

theorem adjoin_prime_eq_top [IsAlgClosed k] : polynomialGenerators p H.linearTerm := fun y => by
  obtain ⟨c, hc, h⟩ := H.T.adjoin_eq_top y.2
  exact ⟨fun a => ⟨c a, hc a⟩, Subtype.ext (by
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, IntermediateField.coe_pow, H.coe_monomial]
    exact h)⟩

theorem coe_natMonomial (b : Fin n → ℕ) : ((monomialNat H.linearTerm b : lattice L τb) : tiltMaximalIdeal p w) = inclusionMap p w (∏ i, τb i ^ b i) := by
  simp [monomialNat, linearTerm, map_prod, map_pow]

open Classical in
noncomputable def psiMap (M : ℕ) (u : tiltMaximalIdeal p w) : tiltMaximalIdeal p w :=
  if h : u ^ p ^ M ∈ lattice L τb then (((psi p H.derivation)^[M] ⟨u ^ p ^ M, h⟩ : lattice L τb) : tiltMaximalIdeal p w) else 0

theorem derivationMap_eq {M : ℕ} {u : tiltMaximalIdeal p w} (h : initialForm L τb M u) :
    H.psiMap M u = (((psi p H.derivation)^[M] ⟨u ^ p ^ M, h⟩ : lattice L τb) : tiltMaximalIdeal p w) := dif_pos h

theorem derivationMap_mem (M : ℕ) (u : tiltMaximalIdeal p w) : H.psiMap M u ∈ lattice L τb := by
  unfold psiMap
  split_ifs
  · exact Subtype.prop _
  · exact zero_mem _

variable [IsAlgClosed k]

theorem derivationMap_succ {M : ℕ} {u : tiltMaximalIdeal p w} (h : initialForm L τb M u) : H.psiMap (M + 1) u = H.psiMap M u := by
  rw [H.derivationMap_eq h, H.derivationMap_eq h.succ]
  have e : (⟨u ^ p ^ (M + 1), h.succ⟩ : lattice L τb) = (⟨u ^ p ^ M, h⟩ : lattice L τb) ^ p :=
    Subtype.ext (by
      change u ^ p ^ (M + 1) = (u ^ p ^ M) ^ p
      rw [pow_succ, pow_mul])
  rw [e, Function.iterate_succ_apply, H.logDeriv.map_pow_self p H.adjoin_prime_eq_top]

theorem derivationMap_le {M M' : ℕ} (hM : M ≤ M') {u : tiltMaximalIdeal p w} (h : initialForm L τb M u) : H.psiMap M' u = H.psiMap M u := by
  induction M', hM using Nat.le_induction with
  | base => rfl
  | succ N hN ih => rw [H.derivationMap_succ (h.mono hN), ih]

theorem derivationMap_add {M : ℕ} {u u' : tiltMaximalIdeal p w} (h : initialForm L τb M u) (h' : initialForm L τb M u') :
    H.psiMap M (u + u') = H.psiMap M u + H.psiMap M u' := by
  rw [H.derivationMap_eq h, H.derivationMap_eq h', H.derivationMap_eq (h.add h')]
  have e : (⟨(u + u') ^ p ^ M, h.add h'⟩ : lattice L τb) = ⟨u ^ p ^ M, h⟩ + ⟨u' ^ p ^ M, h'⟩ :=
    Subtype.ext (by
      change (u + u') ^ p ^ M = u ^ p ^ M + u' ^ p ^ M
      rw [add_pow_char_pow])
  rw [e, H.logDeriv.iterate_add p H.adjoin_prime_eq_top, IntermediateField.coe_add]

theorem derivationMap_sub {M : ℕ} {u u' : tiltMaximalIdeal p w} (h : initialForm L τb M u) (h' : initialForm L τb M u') :
    H.psiMap M (u - u') = H.psiMap M u - H.psiMap M u' := by
  have := H.derivationMap_add (h.sub h') h'
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

include H in
omit [IsAlgClosed k] in
theorem one_le_exponent : 1 ≤ E ^ n := one_le_pow₀ H.logDeriv.one_le

theorem norm_derivationMap {M : ℕ} {u : tiltMaximalIdeal p w} (h : initialForm L τb M u) : tiltFieldValuation p w (H.psiMap M u) ≤ E ^ n * tiltFieldValuation p w u := by
  have h1 := H.logDeriv.norm_iterate_le p H.adjoin_prime_eq_top M ⟨u ^ p ^ M, h⟩
  rw [latticeValuation_apply, latticeValuation_apply, ← H.derivationMap_eq h] at h1
  have h2 : tiltFieldValuation p w (H.psiMap M u) ^ p ^ M ≤ (E ^ n * tiltFieldValuation p w u) ^ p ^ M := by
    have e : tiltFieldValuation p w ((⟨u ^ p ^ M, h⟩ : lattice L τb) : tiltMaximalIdeal p w) = tiltFieldValuation p w u ^ p ^ M := map_pow _ _ _
    rw [e] at h1
    rw [mul_pow]
    exact le_trans (le_mul_of_one_le_left zero_le H.one_le_exponent) h1
  exact (pow_le_pow_iff_left₀ zero_le zero_le (p_pow_ne_zero M)).1 h2

theorem derivationMap_of_mem {x : tiltMaximalIdeal p w} (hx : x ∈ lattice L τb) (M : ℕ) : H.psiMap M x = x := by
  rw [H.derivationMap_eq (initialForm.of_mem hx M)]
  have e : (⟨x ^ p ^ M, initialForm.of_mem hx M⟩ : lattice L τb) = (⟨x, hx⟩ : lattice L τb) ^ p ^ M :=
    Subtype.ext rfl
  rw [e, H.logDeriv.iterate_pow p H.adjoin_prime_eq_top]

include H in
omit [IsAlgClosed k] in
theorem monomial_mem_limitModule {x : tiltMaximalIdeal p w} (hx : x ∈ lattice L τb) (M : ℕ) {q : ℕ} (a : Fin n → Fin q) :
    initialForm L τb M (x * monomialBound τb M a) := by
  rw [initialForm, mul_pow, boundedMonomial_pow]
  exact mul_mem (pow_mem hx _) (inclusion_mem_lattice (prod_mem fun i _ => pow_mem (H.T.generator_mem i) _))

theorem derivationMap_monomial {x : tiltMaximalIdeal p w} (hx : x ∈ lattice L τb) (M : ℕ) (a : Fin n → Fin (p ^ M)) (ha : ∃ i, (a i : ℕ) ≠ 0) :
    H.psiMap M (x * monomialBound τb M a) = 0 := by
  rw [H.derivationMap_eq (H.monomial_mem_limitModule hx M a)]
  have e : (⟨(x * monomialBound τb M a) ^ p ^ M, H.monomial_mem_limitModule hx M a⟩ : lattice L τb) =
      (⟨x, hx⟩ : lattice L τb) ^ p ^ M * monomialNat H.linearTerm (fun i => (a i : ℕ)) :=
    Subtype.ext (by
      change (x * monomialBound τb M a) ^ p ^ M = x ^ p ^ M * ((monomialNat H.linearTerm (fun i => (a i : ℕ)) : lattice L τb) : tiltMaximalIdeal p w)
      rw [H.coe_natMonomial, mul_pow, boundedMonomial_pow])
  obtain ⟨i, hi⟩ := ha
  rw [e, H.logDeriv.iterate_natMonomial p H.adjoin_prime_eq_top M _ _ ⟨i, Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hi) (a i).2⟩]
  rfl

theorem derivationMap_sub_derivationMap {M M' : ℕ} {u u' : tiltMaximalIdeal p w} (h : initialForm L τb M u) (h' : initialForm L τb M' u') :
    tiltFieldValuation p w (H.psiMap M u - H.psiMap M' u') ≤ E ^ n * tiltFieldValuation p w (u - u') := by
  rw [← H.derivationMap_le (le_max_left M M') h, ← H.derivationMap_le (le_max_right M M') h',
    ← H.derivationMap_sub (h.mono (le_max_left M M')) (h'.mono (le_max_right M M'))]
  exact H.norm_derivationMap ((h.mono (le_max_left M M')).sub (h'.mono (le_max_right M M')))

end DerivationData

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower
