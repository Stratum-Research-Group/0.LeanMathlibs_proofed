import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.ValuationBalls.BoundedDualOperator
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis Polynomial

namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower

def basePoint (p n : ℕ) [hp : Fact p.Prime] : Fin n → Fin p := fun _ => ⟨0, hp.out.pos⟩

noncomputable def monomialNat {K : Type*} [Field K] {n : ℕ} (t : Fin n → K) (a : Fin n → ℕ) : K := ∏ j, t j ^ a j

open Classical in
noncomputable def psi {F K : Type*} [Field F] [Field K] [Algebra F K] {n : ℕ} (p : ℕ) [Fact p.Prime]
    (D : Fin n → Derivation F K K) (y : K) : K :=
  if h : ∃ c : K, c ^ p = operator D (basePoint p n) y then h.choose else 0

def polynomialGenerators {K : Type*} [Field K] {n : ℕ} (p : ℕ) (t : Fin n → K) : Prop :=
  ∀ y : K, ∃ c : (Fin n → Fin p) → K, y = ∑ a, c a ^ p * monomial t a

namespace BoundedDualData
variable {F K : Type*} [Field F] [Field K] [Algebra F K] {v : Valuation K ℝ≥0} {n : ℕ}
  {D : Fin n → Derivation F K K} {t : Fin n → K} {E : ℝ≥0} (H : BoundedDualData v D t E)
  (p : ℕ) [Fact p.Prime] [CharP F p] [CharP K p] (hgen : polynomialGenerators p t)

omit [CharP F p] [CharP K p] in
theorem fieldMonomial_zero : monomial t (basePoint p n) = 1 := by simp [monomial, basePoint]

theorem pow_injective {x y : K} (h : x ^ p = y ^ p) : x = y := frobenius_inj K p h

include H hgen

theorem map_pow (y : K) : psi p D y ^ p = operator D (basePoint p n) y := by
  have h : ∃ c : K, c ^ p = operator D (basePoint p n) y := by
    obtain ⟨c, hc⟩ := hgen y
    refine ⟨c (basePoint p n), ?_⟩
    rw [hc, map_sum]
    simp_rw [H.operator_apply_eigenvector p]
    rw [Finset.sum_ite_eq Finset.univ (basePoint p n), if_pos (Finset.mem_univ _), fieldMonomial_zero, mul_one]
  rw [psi, dif_pos h]
  exact h.choose_spec

theorem map_add (x y : K) : psi p D (x + y) = psi p D x + psi p D y := by
  apply pow_injective p
  rw [add_pow_char, H.map_pow p hgen, H.map_pow p hgen, H.map_pow p hgen, _root_.map_add]

theorem map_zero : psi p D 0 = 0 := by
  apply pow_injective p
  rw [H.map_pow p hgen, _root_.map_zero, zero_pow (Fact.out : p.Prime).ne_zero]

theorem map_monomial_eq_smul_self (c : K) (b : Fin n → Fin p) : psi p D (c ^ p * monomial t b) = if b = basePoint p n then c else 0 := by
  apply pow_injective p
  rw [H.map_pow p hgen, H.operator_apply_eigenvector p]
  by_cases h : b = basePoint p n
  · rw [if_pos h.symm, if_pos h, h, fieldMonomial_zero, mul_one]
  · rw [if_neg (Ne.symm h), if_neg h, zero_pow (Fact.out : p.Prime).ne_zero]

theorem norm_map_le (y : K) : v (psi p D y) ^ p ≤ E ^ ((p - 1) * n) * v y := by
  rw [← _root_.map_pow, H.map_pow p hgen]; exact H.operator_norm_le p _ y

omit H hgen [CharP F p] [CharP K p] in
theorem natMonomial_decompose (a : Fin n → ℕ) : monomialNat t a =
    monomialNat t (fun j => a j / p) ^ p * monomial t (fun j => (⟨a j % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩ : Fin p)) := by
  rw [monomialNat, monomialNat, monomial, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← pow_mul, ← pow_add, mul_comm, Nat.div_add_mod]

theorem map_natMonomial (c : K) (a : Fin n → ℕ) :
    psi p D (c ^ p * monomialNat t a) = if ∀ j, p ∣ a j then c * monomialNat t (fun j => a j / p) else 0 := by
  rw [natMonomial_decompose p a, ← mul_assoc, ← mul_pow, H.map_monomial_eq_smul_self p hgen]
  congr 1
  rw [eq_iff_iff, funext_iff]
  refine forall_congr' fun j => ?_
  rw [basePoint, Fin.mk.injEq, Nat.dvd_iff_mod_eq_zero]

theorem iterate_zero (M : ℕ) : (psi p D)^[M] 0 = 0 := by
  induction M with
  | zero => rfl
  | succ M ih => rw [Function.iterate_succ_apply, H.map_zero p hgen, ih]

theorem iterate_add (M : ℕ) (x y : K) : (psi p D)^[M] (x + y) = (psi p D)^[M] x + (psi p D)^[M] y := by
  induction M generalizing x y with
  | zero => rfl
  | succ M ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      H.map_add p hgen, ih]

theorem map_pow_self (c : K) : psi p D (c ^ p) = c := by
  have := H.map_monomial_eq_smul_self p hgen c (basePoint p n)
  rwa [fieldMonomial_zero, mul_one, if_pos rfl] at this

theorem iterate_pow (M : ℕ) (c : K) : (psi p D)^[M] (c ^ p ^ M) = c := by
  induction M with
  | zero => simp
  | succ M ih => rw [Function.iterate_succ_apply, pow_succ, pow_mul, H.map_pow_self p hgen, ih]

theorem iterate_natMonomial (M : ℕ) (c : K) (a : Fin n → ℕ) (ha : ∃ j, ¬ p ^ M ∣ a j) :
    (psi p D)^[M] (c ^ p ^ M * monomialNat t a) = 0 := by
  induction M generalizing a with
  | zero => obtain ⟨j, hj⟩ := ha; exact absurd (by simp) hj
  | succ M ih =>
    rw [Function.iterate_succ_apply, pow_succ, pow_mul, H.map_natMonomial p hgen]
    split_ifs with h
    · refine ih _ ?_
      obtain ⟨j, hj⟩ := ha
      refine ⟨j, fun hd => hj ?_⟩
      rw [pow_succ]
      exact (Nat.dvd_div_iff_mul_dvd (h j)).1 hd |> fun h' => by rwa [mul_comm] at h'
    · exact H.iterate_zero p hgen M

theorem norm_iterate_le (M : ℕ) (y : K) :
    E ^ n * v ((psi p D)^[M] y) ^ p ^ M ≤ (E ^ n) ^ p ^ M * v y := by
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).one_le
  have hB : 0 < (E ^ n) ^ (p - 1) := pow_pos (pow_pos (lt_of_lt_of_le one_pos H.one_le) n) _
  induction M generalizing y with
  | zero => simp
  | succ M ih =>
    rw [Function.iterate_succ_apply]
    have h1 := pow_le_pow_left₀ zero_le (ih (psi p D y)) p
    have h2 := H.norm_map_le p hgen y
    have e1 : (E ^ n * v ((psi p D)^[M] (psi p D y)) ^ p ^ M) ^ p =
        (E ^ n) ^ p * v ((psi p D)^[M] (psi p D y)) ^ p ^ (M + 1) := by rw [mul_pow, pow_succ, pow_mul]
    have e2 : ((E ^ n) ^ p ^ M * v (psi p D y)) ^ p = (E ^ n) ^ p ^ (M + 1) * v (psi p D y) ^ p := by
      rw [mul_pow, pow_succ, pow_mul]
    rw [e1, e2] at h1
    refine le_of_mul_le_mul_left ?_ hB
    calc (E ^ n) ^ (p - 1) * (E ^ n * v ((psi p D)^[M] (psi p D y)) ^ p ^ (M + 1))
        = (E ^ n) ^ p * v ((psi p D)^[M] (psi p D y)) ^ p ^ (M + 1) := by
          rw [← mul_assoc, ← pow_succ, hp1]
      _ ≤ (E ^ n) ^ p ^ (M + 1) * v (psi p D y) ^ p := h1
      _ ≤ (E ^ n) ^ p ^ (M + 1) * (E ^ ((p - 1) * n) * v y) := by gcongr
      _ = (E ^ n) ^ (p - 1) * ((E ^ n) ^ p ^ (M + 1) * v y) := by
          rw [← pow_mul E n (p - 1), mul_comm n (p - 1)]; ring

end BoundedDualData

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower
