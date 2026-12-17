import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.ExpansionDescent
import Desingularization.SemistableReduction.ValuedFields.Charts.Basic
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion.HenselExpansion
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem aeval_mem_integer {ι : Type} {S : Subalgebra (valuationRing k w) Ω} {t : ι → Ω} (ht : ∀ i, t i ∈ S)
    (P : MvPolynomial ι (valuationRing k w)) : MvPolynomial.aeval t P ∈ S := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (ht i)

theorem aeval_sub_aeval_mem_ideal {ι κ : Type} [Fintype κ] {R : Subalgebra (valuationRing k w) Ω} {z : κ → Ω} {t t' : ι → Ω}
    (ht : ∀ i, t i ∈ R) (ht' : ∀ i, t' i ∈ R) (h : ∀ i, initialIdeal R z (t i - t' i))
    (P : MvPolynomial ι (valuationRing k w)) :
    initialIdeal R z (MvPolynomial.aeval t P - MvPolynomial.aeval t' P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using initialIdeal.zero
  | add p q hp hq =>
    have := hp.add hq
    rwa [show MvPolynomial.aeval t p - MvPolynomial.aeval t' p +
      (MvPolynomial.aeval t q - MvPolynomial.aeval t' q) =
      MvPolynomial.aeval t (p + q) - MvPolynomial.aeval t' (p + q) by
        simp only [map_add]; ring] at this
  | mul_X p i hp =>
    have e : MvPolynomial.aeval t (p * MvPolynomial.X i) - MvPolynomial.aeval t' (p * MvPolynomial.X i) =
        t i * (MvPolynomial.aeval t p - MvPolynomial.aeval t' p) +
          MvPolynomial.aeval t' p * (t i - t' i) := by
      simp only [map_mul, MvPolynomial.aeval_X]; ring
    rw [e]
    exact (initialIdeal.mul_left (ht i) hp).add (initialIdeal.mul_left (aeval_mem_integer ht' p) (h i))

theorem map_sub_mem_ideal {ι κ : Type} [Fintype κ] {R : Subalgebra (valuationRing k w) Ω} {z : κ → Ω} {t t' : Option ι → Ω}
    (ht : ∀ i, t i ∈ R) (ht' : ∀ i, t' i ∈ R) (h : ∀ i, initialIdeal R z (t i - t' i))
    (Q : (MvPolynomial (Option ι) (valuationRing k w))[X]) {b : Ω} (hb : b ∈ R) :
    initialIdeal R z ((specialization Q t).eval b - (specialization Q t').eval b) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    have := hp.add hq
    rwa [show (specialization p t).eval b - (specialization p t').eval b + ((specialization q t).eval b - (specialization q t').eval b) =
      (specialization (p + q) t).eval b - (specialization (p + q) t').eval b by
        simp only [specialization, Polynomial.map_add, eval_add]; ring] at this
  | monomial n a =>
    have e : (specialization (Polynomial.monomial n a) t).eval b - (specialization (Polynomial.monomial n a) t').eval b =
        b ^ n * (MvPolynomial.aeval t a - MvPolynomial.aeval t' a) := by
      simp only [specialization, map_monomial, eval_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]; ring
    rw [e]
    exact initialIdeal.mul_left (pow_mem hb n) (aeval_sub_aeval_mem_ideal ht ht' h a)

theorem eval_mem_integer {B : Subalgebra (valuationRing k w) Ω} {P : Polynomial Ω} (hP : ∀ i, P.coeff i ∈ B) {x : Ω}
    (hx : x ∈ B) : P.eval x ∈ B := by
  rw [eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hP i) (pow_mem hx _)

theorem eval_add_eq_add_derivative_mul_add_sq_mul {B : Subalgebra (valuationRing k w) Ω} {P : Polynomial Ω} (hP : ∀ i, P.coeff i ∈ B) {a b : Ω}
    (ha : a ∈ B) (hb : b ∈ B) :
    ∃ H ∈ B, P.eval a = P.eval b + (a - b) * ((derivative P).eval b + (a - b) * H) := by
  have hc : ∀ n, (taylor b P).coeff n ∈ B := by
    intro n
    rw [taylor_coeff]
    refine eval_mem_integer (fun i => ?_) hb
    rw [hasseDeriv_coeff]
    exact mul_mem (_root_.natCast_mem _ _) (hP _)
  have hd : a - b ∈ B := sub_mem ha hb
  have h1 : ∀ Q : Polynomial Ω, Q.eval (a - b) = Q.divX.eval (a - b) * (a - b) + Q.coeff 0 := by
    intro Q
    conv_lhs => rw [← divX_mul_X_add Q]
    simp
  refine ⟨(taylor b P).divX.divX.eval (a - b), eval_mem_integer (fun i => ?_) hd, ?_⟩
  · rw [coeff_divX, coeff_divX]; exact hc _
  · have e0 : P.eval a = (taylor b P).eval (a - b) := by rw [taylor_eval, sub_add_cancel]
    rw [e0, h1, h1 (taylor b P).divX, coeff_divX, taylor_coeff_zero]
    simp only [zero_add, taylor_coeff_one]
    ring

theorem valuation_coeff_le_one {ι : Type} {t : Option ι → Ω} (ht : ∀ i, w (t i) ≤ 1)
    (Q : (MvPolynomial (Option ι) (valuationRing k w))[X]) (i : ℕ) : w ((specialization Q t).coeff i) ≤ 1 := by
  have := aeval_mem_integer (S := ValuationSubringAdjoin.valuationSubring (k := k) (w := w)) (t := t) ht (Q.coeff i)
  rw [specialization, coeff_map]; exact this

theorem valuation_eval_le_one {P : Polynomial Ω} (hP : ∀ i, w (P.coeff i) ≤ 1) {x : Ω}
    (hx : w x ≤ 1) : w (P.eval x) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine w.map_sum_le fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hP i) (pow_le_one₀ zero_le hx)

theorem exists_root_henselization (a : Ω) : a ∈ henselization w (⊤ : IntermediateField k Ω) :=
  ⟨isSeparable_algebraMap (F := (⊤ : IntermediateField k Ω)) (K := Ω) ⟨a, trivial⟩,
    fun ε hε => ⟨a, trivial, by simpa using hε⟩⟩

theorem mul_lt_one_of_le_one_of_lt_one {a b : Ω} (ha : w a < 1) (hb : w b ≤ 1) : w (a * b) < 1 := by
  rw [map_mul]
  calc w a * w b ≤ w a * 1 := mul_le_mul_right hb _
    _ < 1 := by rwa [mul_one]

theorem eq_one_of_valuation_sub_one_lt_one {a b : Ω} (ha : w a = 1) (h : w (a - b) < 1) : w b = 1 := by
  have e2 := Valuation.map_sub_eq_of_lt_left w (x := a) (y := a - b) (by rw [ha]; exact h)
  rwa [sub_sub_cancel, ha] at e2

theorem isUnit_derivative_eval {ι : Type} (Q : (MvPolynomial (Option ι) (valuationRing k w))[X]) (t : Option ι → Ω) :
    derivative (specialization Q t) = specialization (derivative Q) t := derivative_map _ _

end Desingularization.SemistableReduction.RegularModels.ChartExpansion.HenselExpansion
