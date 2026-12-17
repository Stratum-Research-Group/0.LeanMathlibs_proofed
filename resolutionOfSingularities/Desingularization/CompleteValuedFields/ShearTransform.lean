import Desingularization.CompleteValuedFields.AdditiveCurveInClosure

namespace Desingularization.NonarchimedeanAnalysis.AdditiveCurves
open Polynomial

variable {κ : Type*} [Field κ]

lemma IsAdditive.eval_sub {P : κ[X]} (h : IsAdditive P) (a b : κ) : P.eval (a - b) = P.eval a - P.eval b := by
  have := h (a - b) b; rw [sub_add_cancel] at this; rw [this]; ring

section
variable (p : ℕ) [Fact p.Prime] [CharP κ p]

def shear {n : ℕ} (i j : Fin n) (γ : κ) (e : ℕ) : (Fin n → κ) →+ (Fin n → κ) where
  toFun x := fun k => if k = j then x j - γ * x i ^ (p ^ e) else x k
  map_zero' := by
    have : p ^ e ≠ 0 := (pow_pos (Fact.out : p.Prime).pos e).ne'
    ext k; split_ifs <;> simp [zero_pow this]
  map_add' x y := by
    ext k; by_cases h : k = j
    · simp only [h, if_true, Pi.add_apply, add_pow_char_pow]; ring
    · simp [h]

noncomputable def shearInvPolynomials {n : ℕ} (i j : Fin n) (γ : κ) (e : ℕ) :
    Fin n → MvPolynomial (Fin n) κ :=
  fun k => if k = j then MvPolynomial.X j + MvPolynomial.C γ * MvPolynomial.X i ^ (p ^ e)
    else MvPolynomial.X k

variable {p}

lemma evalTuple_shearInvPolynomials {n : ℕ} (i j : Fin n) (γ : κ) (e : ℕ) (y : Fin n → κ) :
    evalTuple (shearInvPolynomials p i j γ e) y = fun k => if k = j then y j + γ * y i ^ (p ^ e) else y k := by
  ext k; simp only [evalTuple, shearInvPolynomials]; split_ifs <;> simp

lemma shear_apply {n : ℕ} (i j : Fin n) (γ : κ) (e : ℕ) (x : Fin n → κ) :
    shear p i j γ e x = fun k => if k = j then x j - γ * x i ^ (p ^ e) else x k := rfl

lemma evalTuple_shearInvPolynomials_shear {n : ℕ} {i j : Fin n} (hij : i ≠ j) (γ : κ) (e : ℕ) (x : Fin n → κ) :
    evalTuple (shearInvPolynomials p i j γ e) (shear p i j γ e x) = x := by
  rw [evalTuple_shearInvPolynomials, shear_apply]; ext k
  by_cases h : k = j
  · subst h; simp [hij]
  · simp [h]

lemma shear_evalTuple_shearInvPolynomials {n : ℕ} {i j : Fin n} (hij : i ≠ j) (γ : κ) (e : ℕ) (y : Fin n → κ) :
    shear p i j γ e (evalTuple (shearInvPolynomials p i j γ e) y) = y := by
  rw [evalTuple_shearInvPolynomials, shear_apply]; ext k
  by_cases h : k = j
  · subst h; simp [hij]
  · simp [h]

lemma evalTuple_shearInvPolynomials_add {n : ℕ} (i j : Fin n) (γ : κ) (e : ℕ) (y z : Fin n → κ) :
    evalTuple (shearInvPolynomials p i j γ e) (y + z) = evalTuple (shearInvPolynomials p i j γ e) y + evalTuple (shearInvPolynomials p i j γ e) z := by
  simp only [evalTuple_shearInvPolynomials]; ext k
  by_cases h : k = j
  · simp only [h, if_true, Pi.add_apply, add_pow_char_pow]; ring
  · simp [h]

end

end Desingularization.NonarchimedeanAnalysis.AdditiveCurves
