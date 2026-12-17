import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.DerivationBases.ApproxFrame
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.CountableValuedDensity.ValuationIndependentMorphism
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {v : Valuation K ℝ≥0} {n : ℕ} {t : Fin n → K} {E : ℝ≥0} {D : Fin n → Derivation k K K}

theorem ApproxFrame.valuation_monomial_le (F : ApproxFrame v t E D) {p : ℕ} (a : Fin n → Fin p) : v (monomial t a) ≤ 1 := by
  unfold monomial
  rw [map_prod]
  refine Finset.prod_le_one' fun i _ => ?_
  rw [map_pow]
  exact pow_le_one₀ zero_le (F.le_one i)

theorem ApproxFrame.le_valuation_monomial (F : ApproxFrame v t E D) {p : ℕ} (a : Fin n → Fin p) :
    1 ≤ E ^ (n * (p - 1)) * v (monomial t a) := by
  have h1 : ∀ i : Fin n, 1 ≤ E ^ (p - 1) * v (t i) ^ (a i : ℕ) := by
    intro i
    have h2 : (a i : ℕ) ≤ p - 1 := by have := (a i).2; omega
    calc 1 ≤ (E * v (t i)) ^ (a i : ℕ) := one_le_pow₀ (F.ge i)
      _ = E ^ (a i : ℕ) * v (t i) ^ (a i : ℕ) := mul_pow _ _ _
      _ ≤ E ^ (p - 1) * v (t i) ^ (a i : ℕ) := by
        gcongr
        exact F.one_le
  have h3 : (1 : ℝ≥0) ≤ ∏ i : Fin n, E ^ (p - 1) * v (t i) ^ (a i : ℕ) :=
    Finset.one_le_prod' fun i _ => h1 i
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
    mul_comm (p - 1) n] at h3
  simpa [monomial, map_prod] using h3

theorem ApproxFrame.valuation_monomial_inv (F : ApproxFrame v t E D) {p : ℕ} (a : Fin n → Fin p) :
    v (monomial t a)⁻¹ ≤ E ^ (n * (p - 1)) := by
  have h0 : v (monomial t a) ≠ 0 := (Valuation.ne_zero_iff v).2 (monomial_ne_zero F a)
  rw [map_inv₀]
  calc (v (monomial t a))⁻¹ = 1 * (v (monomial t a))⁻¹ := (one_mul _).symm
    _ ≤ E ^ (n * (p - 1)) * v (monomial t a) * (v (monomial t a))⁻¹ := by gcongr; exact F.le_valuation_monomial a
    _ = E ^ (n * (p - 1)) := by rw [mul_assoc, mul_inv_cancel₀ h0, mul_one]

def approxConstant (v : Valuation K ℝ≥0) (p : ℕ) {n : ℕ} (t : Fin n → K) (D : Fin n → Derivation k K K) : Prop :=
  ∀ (π : k) (a : K), v (p : K) ≤ v (algebraMap k K π) → v (algebraMap k K π) < 1 → v a ≤ 1 →
    (∀ i, v (D i a) ≤ v (algebraMap k K π) * v (t i)) →
    ∃ h : K, v (a - h ^ p) ≤ v (algebraMap k K π)

section
variable [CharZero k] {p : ℕ} (hp : p.Prime) (hv : v (p : K) < 1) (F : ApproxFrame v t E D)
  (hSH : ∀ i, HasOpNormLe v (aeval (taylorTerm D i) (node k p)) (v (p : K) * E ^ (4 * p)))
include hp hv F

noncomputable def ApproxFrame.gramMatrix (F : ApproxFrame v t E D) (y : K) (a : Fin n → Fin p) : K :=
  (monomial t a)⁻¹ * operatorEval (taylorTerm D) F.constant_spec a y

omit hp hv in
theorem ApproxFrame.sum_coeff_expansion (hp : p.Prime) (y : K) : ∑ a : Fin n → Fin p, F.gramMatrix y a * monomial t a = y := by
  have h1 : ∀ a : Fin n → Fin p, F.gramMatrix y a * monomial t a = operatorEval (taylorTerm D) F.constant_spec a y := by
    intro a
    unfold ApproxFrame.gramMatrix
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (monomial_ne_zero F a), one_mul]
  simp_rw [h1]
  rw [← LinearMap.sum_apply, sum_eigenProjection hp.pos]
  rfl

theorem ApproxFrame.valuation_coeff_le (y : K) (a : Fin n → Fin p) : v (F.gramMatrix y a) ≤ E ^ linearConstant p n * v y := by
  unfold ApproxFrame.gramMatrix
  rw [map_mul]
  calc v (monomial t a)⁻¹ * v (operatorEval (taylorTerm D) F.constant_spec a y)
      ≤ E ^ (n * (p - 1)) * (E ^ (n * (p - 1)) * v y) := by
        gcongr
        · exact F.valuation_monomial_inv a
        · exact eigenProjection_comp hp hv F.constant_spec F.one_le F.operator_spec a y
    _ = E ^ (n * (p - 1) + n * (p - 1)) * v y := by rw [pow_add]; ring
    _ ≤ E ^ linearConstant p n * v y := by
        have := pow_le_pow_right₀ F.one_le (show n * (p - 1) + n * (p - 1) ≤ linearConstant p n by
          unfold linearConstant baseConstant; omega)
        gcongr

include hSH in
theorem ApproxFrame.valuation_derivation_coeff_le (y : K) (a : Fin n → Fin p) (i : Fin n) :
    v (D i (F.gramMatrix y a)) ≤ v (p : K) * E ^ linearConstant p n * v y := by
  have h1 : D i (F.gramMatrix y a) = (monomial t a)⁻¹ *
      (taylorTerm D i (operatorEval (taylorTerm D) F.constant_spec a y) - (((a i : ℕ) : k)) • operatorEval (taylorTerm D) F.constant_spec a y) := by
    unfold ApproxFrame.gramMatrix
    rw [Derivation.leibniz, Derivation.leibniz_inv, F.derivation_monomial, Algebra.smul_def (((a i : ℕ) : k)),
      map_natCast, twistedOperator_apply]
    simp only [smul_eq_mul]
    field_simp [monomial_ne_zero F a]
    ring
  rw [h1, map_mul]
  calc v (monomial t a)⁻¹ * v (taylorTerm D i (operatorEval (taylorTerm D) F.constant_spec a y) - (((a i : ℕ) : k)) • operatorEval (taylorTerm D) F.constant_spec a y)
      ≤ E ^ (n * (p - 1)) * (v (p : K) * E ^ (4 * p + n * (p - 1)) * v y) := by
        gcongr
        · exact F.valuation_monomial_inv a
        · exact sub_eigenProjection_comp hp hv F.constant_spec F.one_le F.operator_spec hSH a i y
    _ = v (p : K) * E ^ linearConstant p n * v y := by
        unfold linearConstant baseConstant
        rw [pow_add _ (4 * p + n * (p - 1))]; ring

include hSH in
theorem ApproxFrame.surjective (hG : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (v.comap (algebraMap k K))) (hK : approxConstant v p t D) {ρ : ℝ≥0}
    (hρ : ρ ^ 2 = v (p : K)) (hsm : E ^ constantSeq p n * ρ < 1) (y : K) (hy : v y ≤ 1) :
    ∃ x : (Fin n → Fin p) → K, (∀ a, v (x a) ^ p ≤ E ^ linearConstant p n) ∧
      v (∑ a, x a ^ p * monomial t a - y) ≤ ρ := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : IsAlgClosed k := hG.1
  have hE := F.one_le
  have hp0 : v (p : K) ≠ 0 := (Valuation.ne_zero_iff v).2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hρ0 : 0 < ρ := by
    rw [pos_iff_ne_zero]; rintro rfl; exact hp0 (by rw [← hρ]; simp)
  have hC1 : 0 < E ^ linearConstant p n := pow_pos (lt_of_lt_of_le one_pos hE) _
  have hρ1 : ρ < 1 := lt_of_le_of_lt (le_mul_of_one_le_left zero_le (one_le_pow₀ hE)) hsm
  have h1 : v (p : K) * E / ρ < (E ^ linearConstant p n)⁻¹ := by
    rw [div_lt_iff₀ hρ0, lt_inv_mul_iff₀ hC1, ← hρ]
    calc E ^ linearConstant p n * (ρ ^ 2 * E) = (E ^ constantSeq p n * ρ) * ρ := by unfold constantSeq; rw [pow_succ]; ring
      _ < 1 * ρ := mul_lt_mul_of_pos_right hsm hρ0
      _ = ρ := one_mul ρ
  obtain ⟨γ, hγ0, hγ1, hγ2⟩ := Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.CountableValuedDensity.dense_of_isAlgClosedNontrivialCountableValued hG
    (div_pos (mul_pos (pos_iff_ne_zero.2 hp0) (lt_of_lt_of_le one_pos hE)) hρ0) h1
  rw [div_lt_iff₀ hρ0] at hγ1
  obtain ⟨π, -, hπ1, hπ2⟩ := Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.CountableValuedDensity.dense_of_isAlgClosedNontrivialCountableValued hG
    (mul_pos (pos_iff_ne_zero.2 hp0) (lt_of_lt_of_le one_pos hE)) hγ1
  have hγE : v (algebraMap k K γ) * E ^ linearConstant p n ≤ 1 := by
    calc v (algebraMap k K γ) * E ^ linearConstant p n ≤ (E ^ linearConstant p n)⁻¹ * E ^ linearConstant p n := by gcongr
      _ = 1 := inv_mul_cancel₀ hC1.ne'
  have hγ1' : v (algebraMap k K γ) ≤ 1 :=
    (le_mul_of_one_le_right zero_le (one_le_pow₀ hE)).trans hγE
  have hγv : v (algebraMap k K γ) ≠ 0 :=
    (Valuation.ne_zero_iff v).2 ((_root_.map_ne_zero (algebraMap k K)).2 hγ0)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq γ hp.pos
  have hc0 : algebraMap k K c ≠ 0 := by
    rw [_root_.map_ne_zero]; rintro rfl; rw [zero_pow hp.ne_zero] at hc; exact hγ0 hc.symm
  have hcK : algebraMap k K c ^ p = algebraMap k K γ := by rw [← map_pow, hc]
  have key : ∀ a : Fin n → Fin p, ∃ h : K, v (algebraMap k K γ * F.gramMatrix y a - h ^ p) ≤
      v (algebraMap k K π) := by
    intro a
    refine hK π _ ((le_mul_of_one_le_right zero_le hE).trans hπ1.le) ?_ ?_ fun i => ?_
    · calc v (algebraMap k K π) < v (algebraMap k K γ) * ρ := hπ2
        _ ≤ 1 * 1 := mul_le_mul' hγ1' hρ1.le
        _ = 1 := one_mul 1
    · rw [map_mul]
      calc v (algebraMap k K γ) * v (F.gramMatrix y a) ≤ v (algebraMap k K γ) * (E ^ linearConstant p n * 1) := by
            gcongr; exact (F.valuation_coeff_le hp hv y a).trans (by gcongr)
        _ ≤ 1 := by rw [mul_one]; exact hγE
    · have h2 : D i (algebraMap k K γ * F.gramMatrix y a) = algebraMap k K γ * D i (F.gramMatrix y a) := by
        rw [← Algebra.smul_def, Derivation.map_smul, Algebra.smul_def]
      rw [h2, map_mul]
      calc v (algebraMap k K γ) * v (D i (F.gramMatrix y a))
          ≤ v (algebraMap k K γ) * (v (p : K) * E ^ linearConstant p n * 1) := by
            gcongr; exact (F.valuation_derivation_coeff_le hp hv hSH y a i).trans (by gcongr)
        _ = v (p : K) * (v (algebraMap k K γ) * E ^ linearConstant p n) := by ring
        _ ≤ v (p : K) * 1 := by gcongr
        _ ≤ v (p : K) * (E * v (t i)) := by gcongr; exact F.ge i
        _ = v (p : K) * E * v (t i) := by ring
        _ ≤ v (algebraMap k K π) * v (t i) := by gcongr
  choose h hh using key
  have hx : ∀ a, v ((h a / algebraMap k K c) ^ p - F.gramMatrix y a) ≤ ρ := by
    intro a
    have h3 : (h a / algebraMap k K c) ^ p - F.gramMatrix y a =
        -((algebraMap k K γ)⁻¹ * (algebraMap k K γ * F.gramMatrix y a - h a ^ p)) := by
      rw [div_pow, hcK]
      have := (_root_.map_ne_zero (algebraMap k K)).2 hγ0
      field_simp
      ring
    rw [h3, Valuation.map_neg, map_mul, map_inv₀, inv_mul_le_iff₀ (pos_iff_ne_zero.2 hγv)]
    exact (hh a).trans hπ2.le
  refine ⟨fun a => h a / algebraMap k K c, fun a => ?_, ?_⟩
  · rw [← map_pow]
    have h4 : (h a / algebraMap k K c) ^ p = ((h a / algebraMap k K c) ^ p - F.gramMatrix y a) + F.gramMatrix y a := by
      ring
    rw [h4]
    refine (v.map_add _ _).trans (max_le ((hx a).trans (hρ1.le.trans (one_le_pow₀ hE))) ?_)
    exact (F.valuation_coeff_le hp hv y a).trans (mul_le_of_le_one_right zero_le hy)
  · have h5 : ∑ a, (h a / algebraMap k K c) ^ p * monomial t a - y =
        ∑ a, ((h a / algebraMap k K c) ^ p - F.gramMatrix y a) * monomial t a := by
      conv_lhs => rw [← F.sum_coeff_expansion hp y]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [h5]
    refine v.map_sum_le fun a _ => ?_
    rw [map_mul]
    exact (mul_le_mul' (hx a) (F.valuation_monomial_le a)).trans (by rw [mul_one])

end

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis
