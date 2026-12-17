import Mathlib
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.BinomialCongruence
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.AdditiveCurves
open Polynomial

variable {κ : Type*} [Field κ]

def IsAdditive (P : κ[X]) : Prop := ∀ a b : κ, P.eval (a + b) = P.eval a + P.eval b

lemma IsAdditive.eval_zero {P : κ[X]} (h : IsAdditive P) : P.eval 0 = 0 := by
  have := h 0 0
  simp at this
  exact this

lemma isAdditive_zero : IsAdditive (0 : κ[X]) := fun a b => by simp

lemma IsAdditive.add {P Q : κ[X]} (hP : IsAdditive P) (hQ : IsAdditive Q) : IsAdditive (P + Q) := fun a b => by
  simp [hP a b, hQ a b]
  ring

lemma IsAdditive.comp {P Q : κ[X]} (hP : IsAdditive P) (hQ : IsAdditive Q) : IsAdditive (P.comp Q) := fun a b => by
  simp only [eval_comp]
  rw [hQ a b, hP]

lemma isAdditive_X : IsAdditive (X : κ[X]) := fun a b => by simp

lemma isAdditive_C_mul_X_pow (p : ℕ) [Fact p.Prime] [CharP κ p] (c : κ) (e : ℕ) :
    IsAdditive (C c * X ^ (p ^ e) : κ[X]) := fun a b => by
  simp [add_pow_char_pow, mul_add]

lemma natDegree_of_isAdditive [Infinite κ] (p : ℕ) [Fact p.Prime] [CharP κ p] {P : κ[X]} (hP : IsAdditive P)
    (h0 : P ≠ 0) : ∃ e, P.natDegree = p ^ e := by
  set D := P.natDegree with hDdef
  have hD : 1 ≤ D := by
    by_contra h
    have h' : P.natDegree = 0 := by omega
    rw [Polynomial.natDegree_eq_zero] at h'
    obtain ⟨x, hx⟩ := h'
    have := hP.eval_zero
    rw [← hx] at this
    simp at this
    exact h0 (by rw [← hx, this]; simp)
  by_contra hne
  push Not at hne
  obtain ⟨j, hj0, hjD, hnd⟩ := Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ElementaryMatrixFiltration.exists_choose_not_dvd p D hD (fun e h => hne e h)
  have hz : hasseDeriv j P - C (P.coeff j) = 0 := by
    apply Polynomial.funext
    intro b
    simp only [eval_sub, eval_C, eval_zero]
    rw [← taylor_coeff]
    have ht : taylor b P = P + C (P.eval b) := by
      apply Polynomial.funext
      intro a
      simp [taylor_eval, hP a b]
    rw [ht, coeff_add, coeff_C, if_neg (by omega)]
    simp
  have h1 := congrArg (fun Q => Q.coeff (D - j)) hz
  simp only [coeff_sub, hasseDeriv_coeff, coeff_C, coeff_zero] at h1
  rw [if_neg (by omega), Nat.sub_add_cancel hjD.le] at h1
  have hlc : P.coeff D ≠ 0 := by
    rw [hDdef]
    exact Polynomial.leadingCoeff_ne_zero.mpr h0
  have h2 : ((D.choose j : ℕ) : κ) = 0 := by
    have : ((D.choose j : ℕ) : κ) * P.coeff D = 0 := by simpa using h1
    exact (mul_eq_zero.mp this).resolve_right hlc
  exact hnd ((CharP.cast_eq_zero_iff κ p _).mp h2)

lemma eval_aeval_polynomial {n : ℕ} (c : Fin n → κ[X]) (g : MvPolynomial (Fin n) κ) (a : κ) :
    (MvPolynomial.aeval c g).eval a = MvPolynomial.eval (fun i => (c i).eval a) g := by
  induction g using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

lemma eval_aeval_mvPolynomial {n m : ℕ} (h : Fin n → MvPolynomial (Fin m) κ) (g : MvPolynomial (Fin n) κ)
    (x : Fin m → κ) :
    MvPolynomial.eval x (MvPolynomial.aeval h g) =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (h i)) g := by
  induction g using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]

noncomputable def shift {n : ℕ} (b : Fin n → κ) (f : MvPolynomial (Fin n) κ) :
    MvPolynomial (Fin n) κ :=
  MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (b i)) f

lemma eval_shift {n : ℕ} (b x : Fin n → κ) (f : MvPolynomial (Fin n) κ) :
    MvPolynomial.eval x (shift b f) = MvPolynomial.eval (x + b) f := by
  rw [shift, eval_aeval_mvPolynomial]
  have : (fun i => MvPolynomial.eval x (MvPolynomial.X i + MvPolynomial.C (b i))) = x + b := by
    ext i
    simp
  rw [this]

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.AdditiveCurves
