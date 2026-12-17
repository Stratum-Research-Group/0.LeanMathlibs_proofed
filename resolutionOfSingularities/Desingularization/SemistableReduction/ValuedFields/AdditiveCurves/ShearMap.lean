import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AdmissibleEvaluation
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.AdditiveCurves
open Polynomial

variable {κ : Type*} [Field κ]

lemma IsAdditive.sub {P : κ[X]} (h : IsAdditive P) (a b : κ) : P.eval (a - b) = P.eval a - P.eval b := by
  have key := h (a - b) b
  rw [sub_add_cancel] at key
  rw [key]
  ring

section
variable (p : ℕ) [Fact p.Prime] [CharP κ p]

def shearHom {n : ℕ} (i j : Fin n) (γ : κ) (e : ℕ) : (Fin n → κ) →+ (Fin n → κ) where
  toFun x := fun k => if k = j then x j - γ * x i ^ (p ^ e) else x k
  map_zero' := by
    have : p ^ e ≠ 0 := (pow_pos (Fact.out : p.Prime).pos e).ne'
    ext k; split_ifs <;> simp [zero_pow this]
  map_add' x y := by
    ext k; by_cases h : k = j
    · simp only [h, if_true, Pi.add_apply, add_pow_char_pow]; ring
    · simp [h]

noncomputable def shearInv {n : ℕ} (i j : Fin n) (γ : κ) (e : ℕ) :
    Fin n → MvPolynomial (Fin n) κ :=
  fun k => if k = j then MvPolynomial.X j + MvPolynomial.C γ * MvPolynomial.X i ^ (p ^ e)
    else MvPolynomial.X k

variable {p}

lemma eval_shear_symm {n : ℕ} (i j : Fin n) (γ : κ) (e : ℕ) (y : Fin n → κ) :
    evalAtT (shearInv p i j γ e) y = fun k => if k = j then y j + γ * y i ^ (p ^ e) else y k := by
  ext k
  simp only [evalAtT, shearInv]
  split_ifs <;> simp

lemma shearHom_apply {n : ℕ} (i j : Fin n) (γ : κ) (e : ℕ) (x : Fin n → κ) :
    shearHom p i j γ e x = fun k => if k = j then x j - γ * x i ^ (p ^ e) else x k := rfl

lemma shear_fst {n : ℕ} {i j : Fin n} (hij : i ≠ j) (γ : κ) (e : ℕ) (x : Fin n → κ) :
    evalAtT (shearInv p i j γ e) (shearHom p i j γ e x) = x := by
  rw [eval_shear_symm, shearHom_apply]
  ext k
  by_cases h : k = j
  · subst h; simp [hij]
  · simp [h]

lemma shear_snd {n : ℕ} {i j : Fin n} (hij : i ≠ j) (γ : κ) (e : ℕ) (y : Fin n → κ) :
    shearHom p i j γ e (evalAtT (shearInv p i j γ e) y) = y := by
  rw [eval_shear_symm, shearHom_apply]
  ext k
  by_cases h : k = j
  · subst h; simp [hij]
  · simp [h]

lemma shear_isAdditive {n : ℕ} (i j : Fin n) (γ : κ) (e : ℕ) (y z : Fin n → κ) :
    evalAtT (shearInv p i j γ e) (y + z) = evalAtT (shearInv p i j γ e) y + evalAtT (shearInv p i j γ e) z := by
  simp only [eval_shear_symm]
  ext k
  by_cases h : k = j
  · simp only [h, if_true, Pi.add_apply, add_pow_char_pow]; ring
  · simp [h]

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.AdditiveCurves
