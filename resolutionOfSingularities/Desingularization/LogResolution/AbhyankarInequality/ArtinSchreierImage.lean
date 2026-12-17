import Desingularization.LogResolution.AbhyankarInequality.LocalMonomializationReductions
open Polynomial

universe u
namespace Desingularization.LogResolution.Henselization.ArtinSchreierReducedForm

variable {C : Type u} [Field C] [IsAlgClosed C] {p : ℕ} [hp : Fact p.Prime] [CharP C p]

theorem eq_of_pow_pow_eq {j : ℕ} {a b : C} (h : a ^ p ^ j = b ^ p ^ j) : a = b := by
  have : (a - b) ^ p ^ j = 0 := by rw [sub_pow_char_pow, h, sub_self]
  exact sub_eq_zero.mp (pow_eq_zero_iff (pow_ne_zero _ hp.out.ne_zero) |>.mp this)

variable (p) in
noncomputable def pPowRoot (j : ℕ) (x : C) : C :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq x (pow_pos hp.out.pos j))

theorem pPowRoot_pow (j : ℕ) (x : C) : pPowRoot p j x ^ p ^ j = x :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq x (pow_pos hp.out.pos j))

theorem pPowRoot_add (j : ℕ) (x y : C) : pPowRoot p j (x + y) = pPowRoot p j x + pPowRoot p j y :=
  eq_of_pow_pow_eq (by rw [pPowRoot_pow, add_pow_char_pow, pPowRoot_pow, pPowRoot_pow])

theorem pPowRoot_zero (j : ℕ) : pPowRoot p j (0 : C) = 0 :=
  eq_of_pow_pow_eq (by rw [pPowRoot_pow, zero_pow (pow_ne_zero _ hp.out.ne_zero)])

theorem pPowRoot_sub (j : ℕ) (x y : C) : pPowRoot p j (x - y) = pPowRoot p j x - pPowRoot p j y :=
  eq_of_pow_pow_eq (by rw [pPowRoot_pow, sub_pow_char_pow, pPowRoot_pow, pPowRoot_pow])

theorem pPowRoot_succ_pow_char (j : ℕ) (x : C) : pPowRoot p (j + 1) (x ^ p) = pPowRoot p j x :=
  eq_of_pow_pow_eq (j := j + 1) (by rw [pPowRoot_pow, pow_succ, pow_mul, pPowRoot_pow])

variable (p) in
noncomputable def artinSchreierImage (C : Type u) [Field C] [CharP C p] : AddSubgroup C[X] :=
  ((frobenius C[X] p : C[X] →+* C[X]).toAddMonoidHom - AddMonoidHom.id C[X]).range

theorem mem_artinSchreierImage_iff {Q : C[X]} : Q ∈ artinSchreierImage p C ↔ ∃ R : C[X], R ^ p - R = Q := by
  simp [artinSchreierImage, frobenius_def]

theorem pow_sub_self_mem_artinSchreierImage (R : C[X]) : R ^ p - R ∈ artinSchreierImage p C := mem_artinSchreierImage_iff.mpr ⟨R, rfl⟩

theorem C_mem_artinSchreierImage (a : C) : Polynomial.C a ∈ artinSchreierImage p C := by
  have hdeg : degree (X ^ p - X - Polynomial.C a : C[X]) ≠ 0 := by
    rw [sub_sub, degree_sub_eq_left_of_degree_lt] <;> rw [degree_X_pow]
    · exact_mod_cast hp.out.ne_zero
    · calc degree (X + Polynomial.C a) ≤ 1 := by
            refine (degree_add_le _ _).trans (max_le degree_X_le (degree_C_le.trans (by norm_num)))
        _ < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg
  simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hx
  exact mem_artinSchreierImage_iff.mpr ⟨Polynomial.C x, by rw [← C_pow, ← C_sub, hx]⟩

theorem monomial_sub_monomial_mem_artinSchreierImage (i : ℕ) : ∀ (j : ℕ) (b : C), monomial (i * p ^ j) (b ^ p ^ j) - monomial i b ∈ artinSchreierImage p C := by
  intro j
  induction j with
  | zero => intro b; simp
  | succ j ih =>
    intro b
    have h1 : monomial (i * p ^ (j + 1)) (b ^ p ^ (j + 1)) = (monomial (i * p ^ j) (b ^ p ^ j)) ^ p := by
      rw [monomial_pow, pow_succ, ← mul_assoc, pow_mul]
    have := add_mem (pow_sub_self_mem_artinSchreierImage (p := p) (monomial (i * p ^ j) (b ^ p ^ j))) (ih b)
    rw [h1]; convert this using 1; abel

end Desingularization.LogResolution.Henselization.ArtinSchreierReducedForm
