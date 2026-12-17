import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.DerivationBases.ApproxFrame
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {v : Valuation K ℝ≥0} {n : ℕ} {t : Fin n → K} {E : ℝ≥0} {D : Fin n → Derivation k K K} {p : ℕ}

def derivX (D : Fin n → Derivation k K K) (i : Fin n) (x : (Fin n → Fin p) → K) : (Fin n → Fin p) → K :=
  fun a => ((a i : ℕ) : K) * x a + (p : K) * D i (x a)

theorem derivation_natCast_mul (δ : Derivation k K K) (m : ℕ) (h : K) : δ ((m : K) * h) = (m : K) * δ h := by
  rw [Derivation.leibniz, Derivation.map_natCast]; simp

theorem ApproxFrame.coordDerivation_comm (F : ApproxFrame v t E D) (i j : Fin n) (x : (Fin n → Fin p) → K) :
    derivX D i (derivX D j x) = derivX D j (derivX D i x) := by
  funext a
  simp only [derivX, map_add, derivation_natCast_mul, F.comm i j (x a)]
  ring

section
variable (F : ApproxFrame v t E D) (hpE : v (p : K) * E ≤ 1)
include F hpE

theorem ApproxFrame.valuation_partialDerivation_le (i : Fin n) (h : K) : v ((p : K) * D i h) ≤ v (p : K) * E * v h := by
  rw [map_mul, mul_assoc]
  gcongr
  exact F.bound i h

theorem ApproxFrame.valuation_coordDerivation_le (i : Fin n) (x : (Fin n → Fin p) → K) (a : Fin n → Fin p) :
    v (derivX D i x a) ≤ v (x a) := by
  refine (v.map_add _ _).trans (max_le ?_ ?_)
  · rw [map_mul]; exact mul_le_of_le_one_left zero_le (valuation_natCast_le_one v _)
  · exact (F.valuation_partialDerivation_le hpE i (x a)).trans (mul_le_of_le_one_left zero_le hpE)

theorem ApproxFrame.coordDerivation_pow (hp : p.Prime) (i : Fin n) (x : (Fin n → Fin p) → K) (a : Fin n → Fin p) :
    v (derivX D i x a ^ p - ((a i : ℕ) : K) * x a ^ p) ≤ v (p : K) * E * v (x a) ^ p := by
  have hE := F.one_le
  have h0 : derivX D i x a ^ p - ((a i : ℕ) : K) * x a ^ p =
      ((((a i : ℕ) : K) * x a + (p : K) * D i (x a)) ^ p -
        ((((a i : ℕ) : K) * x a) ^ p + ((p : K) * D i (x a)) ^ p)) + ((p : K) * D i (x a)) ^ p +
        ((((a i : ℕ) : K)) ^ p - ((a i : ℕ) : K)) * x a ^ p := by
    unfold derivX; ring
  rw [h0]
  refine (v.map_add _ _).trans (max_le ((v.map_add _ _).trans (max_le ?_ ?_)) ?_)
  · refine (valuation_add_pow_sub hp (M := v (x a)) ?_ ?_).trans ?_
    · rw [map_mul]; exact mul_le_of_le_one_left zero_le (valuation_natCast_le_one v _)
    · exact (F.valuation_partialDerivation_le hpE i (x a)).trans (mul_le_of_le_one_left zero_le hpE)
    · gcongr
      exact le_mul_of_one_le_right zero_le hE
  · rw [map_pow]
    calc v ((p : K) * D i (x a)) ^ p ≤ (v (p : K) * E * v (x a)) ^ p := by
          gcongr; exact F.valuation_partialDerivation_le hpE i (x a)
      _ = (v (p : K) * E) ^ p * v (x a) ^ p := mul_pow _ _ _
      _ ≤ v (p : K) * E * v (x a) ^ p := by
          gcongr
          exact pow_le_of_le_one zero_le hpE hp.ne_zero
  · rw [map_mul, map_pow]
    gcongr
    exact (valuation_pow_prime_sub_self hp _).trans (le_mul_of_one_le_right zero_le hE)

theorem ApproxFrame.derivation_generator (hp : p.Prime) (i : Fin n) (x : (Fin n → Fin p) → K) {m : ℝ≥0}
    (hm : ∀ a, v (x a ^ p * monomial t a) ≤ m) :
    v (∑ a, derivX D i x a ^ p * monomial t a - D i (∑ a, x a ^ p * monomial t a)) ≤ v (p : K) * E * m := by
  rw [map_sum, ← Finset.sum_sub_distrib]
  refine v.map_sum_le fun a _ => ?_
  have h1 : derivX D i x a ^ p * monomial t a - D i (x a ^ p * monomial t a) =
      (derivX D i x a ^ p - ((a i : ℕ) : K) * x a ^ p) * monomial t a -
        (taylorTerm D i (x a ^ p * monomial t a) - (((a i : ℕ) : k)) • (x a ^ p * monomial t a)) := by
    rw [twistedOperator_apply, Algebra.smul_def (((a i : ℕ) : k)), map_natCast]; ring
  rw [h1]
  refine (v.map_sub _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    calc v (derivX D i x a ^ p - ((a i : ℕ) : K) * x a ^ p) * v (monomial t a)
        ≤ v (p : K) * E * v (x a) ^ p * v (monomial t a) := by gcongr; exact F.coordDerivation_pow hpE hp i x a
      _ = v (p : K) * E * v (x a ^ p * monomial t a) := by rw [map_mul, map_pow]; ring
      _ ≤ v (p : K) * E * m := by gcongr; exact hm a
  · refine (F.isApproxEigen hp.pos i a (x a)).trans ?_
    gcongr
    exact hm a

end

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis
