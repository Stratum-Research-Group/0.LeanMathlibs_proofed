import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.GeometricConvergence
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.WeierstrassAffine
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def polynomialEvaluation (E : Subfield P) {σ : Type} (q : MvPolynomial σ P) : Prop :=
  ∀ α, q.coeff α ∈ E ∧ ‖q.coeff α‖ ≤ 1

section
variable (E : Subfield P) {σ : Type}

lemma polynomialEval_zero : polynomialEvaluation E (0 : MvPolynomial σ P) := fun α => by simp [E.zero_mem]

lemma polynomialEval_add {p q : MvPolynomial σ P} (hp : polynomialEvaluation E p) (hq : polynomialEvaluation E q) : polynomialEvaluation E (p + q) :=
  fun α => by
    rw [MvPolynomial.coeff_add_apply]
    exact ⟨E.add_mem (hp α).1 (hq α).1,
      (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LogarithmicDerivation.norm_add _ _).trans (max_le (hp α).2 (hq α).2)⟩

lemma polynomialEval_C {c : P} (hc : c ∈ E) (hc1 : ‖c‖ ≤ 1) :
    polynomialEvaluation E (MvPolynomial.C c : MvPolynomial σ P) :=
  fun α => by
    classical
    rw [MvPolynomial.coeff_C]
    split_ifs
    · exact ⟨hc, hc1⟩
    · simp [E.zero_mem]

lemma polynomialEval_one : polynomialEvaluation E (1 : MvPolynomial σ P) := by
  simpa using polynomialEval_C E (σ := σ) E.one_mem (by simp)

lemma polynomialEval_X (ν : σ) : polynomialEvaluation E (MvPolynomial.X ν : MvPolynomial σ P) := fun α => by
  classical
  rw [MvPolynomial.coeff_X']
  split_ifs
  · exact ⟨E.one_mem, by simp⟩
  · simp [E.zero_mem]

lemma polynomialEval_mul {p q : MvPolynomial σ P} (hp : polynomialEvaluation E p) (hq : polynomialEvaluation E q) : polynomialEvaluation E (p * q) :=
  fun α => by
    classical
    rw [MvPolynomial.coeff_mul]
    refine ⟨E.sum_mem fun x _ => E.mul_mem (hp _).1 (hq _).1,
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_⟩
    rw [norm_mul]
    exact mul_le_one₀ (hp _).2 (norm_nonneg _) (hq _).2

end

section
variable (E : Subfield P) {M : ℕ} (D : ℕ) {r : ℕ} (x : Fin M → P) (a₀ : Fin r → P)

noncomputable def weightSpace (J : Fin M → Fin D) : P := ∏ b, x b ^ (J b : ℕ)

def affineSpec (y : P) : Prop := ∃ q : (Fin M → Fin D) → MvPolynomial (Fin r) P, (∀ J, polynomialEvaluation E (q J)) ∧
  y = ∑ J, MvPolynomial.eval a₀ (q J) * weightSpace D x J

variable {D x a₀ E}

lemma span_zero : affineSpec E D x a₀ 0 := ⟨fun _ => 0, fun _ => polynomialEval_zero E, by simp⟩

lemma span_add {y y' : P} (h : affineSpec E D x a₀ y) (h' : affineSpec E D x a₀ y') : affineSpec E D x a₀ (y + y') := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨q', hq', rfl⟩ := h'
  refine ⟨fun J => q J + q' J, fun J => polynomialEval_add E (hq J) (hq' J), ?_⟩
  simp only [map_add, add_mul, Finset.sum_add_distrib]

lemma span_sum {ι : Type*} (s : Finset ι) (f : ι → P) (h : ∀ i ∈ s, affineSpec E D x a₀ (f i)) :
    affineSpec E D x a₀ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using span_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact span_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma span_mul_eval {R : MvPolynomial (Fin r) P} (hR : polynomialEvaluation E R) {y : P} (h : affineSpec E D x a₀ y) :
    affineSpec E D x a₀ (MvPolynomial.eval a₀ R * y) := by
  obtain ⟨q, hq, rfl⟩ := h
  refine ⟨fun J => R * q J, fun J => polynomialEval_mul E hR (hq J), ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_mul]; ring

lemma span_weierstrass (J : Fin M → Fin D) : affineSpec E D x a₀ (weightSpace D x J) := by
  classical
  refine ⟨fun J' => if J' = J then 1 else 0, fun J' => ?_, ?_⟩
  · show polynomialEvaluation E (if J' = J then 1 else 0)
    split_ifs
    · exact polynomialEval_one E
    · exact polynomialEval_zero E
  · simp only [apply_ite (MvPolynomial.eval a₀), map_one, map_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma weierstrass_update (J : Fin M → Fin D) (a : Fin M) (v : Fin D) :
    weightSpace D x (Function.update J a v) = x a ^ (v : ℕ) * ∏ b ∈ Finset.univ.erase a, x b ^ (J b : ℕ) := by
  classical
  rw [weightSpace, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun b hb => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]

lemma weierstrass_eq (J : Fin M → Fin D) (a : Fin M) :
    weightSpace D x J = x a ^ (J a : ℕ) * ∏ b ∈ Finset.univ.erase a, x b ^ (J b : ℕ) := by
  classical
  rw [← weierstrass_update, Function.update_eq_self]

variable (idx : Fin M → Fin D → Fin r)
  (hx : ∀ a, x a ^ D = ∑ i, a₀ (idx a i) * x a ^ (i : ℕ))
include hx

lemma span_X_mul_weierstrass (a : Fin M) (J : Fin M → Fin D) : affineSpec E D x a₀ (x a * weightSpace D x J) := by
  classical
  by_cases h : (J a : ℕ) + 1 < D
  · have : x a * weightSpace D x J = weightSpace D x (Function.update J a ⟨J a + 1, h⟩) := by
      rw [weierstrass_update, weierstrass_eq J a]; simp only; ring
    rw [this]; exact span_weierstrass _
  · have hD : (J a : ℕ) + 1 = D := le_antisymm (J a).2 (not_lt.1 h)
    have : x a * weightSpace D x J = ∑ i : Fin D, MvPolynomial.eval a₀ (MvPolynomial.X (idx a i)) *
        weightSpace D x (Function.update J a i) := by
      simp only [weierstrass_update, MvPolynomial.eval_X]
      rw [weierstrass_eq J a, ← mul_assoc, ← pow_succ', hD, hx a, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    exact span_sum _ _ fun i _ => span_mul_eval (polynomialEval_X E _) (span_weierstrass _)

lemma span_mul_X (a : Fin M) {y : P} (h : affineSpec E D x a₀ y) : affineSpec E D x a₀ (x a * y) := by
  obtain ⟨q, hq, rfl⟩ := h
  rw [Finset.mul_sum]
  refine span_sum _ _ fun J _ => ?_
  rw [show x a * (MvPolynomial.eval a₀ (q J) * weightSpace D x J) =
    MvPolynomial.eval a₀ (q J) * (x a * weightSpace D x J) by ring]
  exact span_mul_eval (hq J) (span_X_mul_weierstrass idx hx a J)

lemma span_mono [NeZero D] (I : Fin M →₀ ℕ) : affineSpec E D x a₀ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial x I) := by
  classical
  induction I using Finsupp.induction with
  | zero =>
    have : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial x 0 = weightSpace D x 0 := by simp [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, weightSpace]
    rw [this]; exact span_weierstrass _
  | single_add a b f _ _ ih =>
    rw [monomial_add, monomial_single]
    clear * - ih hx
    induction b with
    | zero => simpa using ih
    | succ n ihn => rw [pow_succ', mul_assoc]; exact span_mul_X idx hx a ihn

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.WeierstrassAffine
