import Desingularization.SemistableReduction.AbhyankarInequality.LocalMonomializationProperties
open Polynomial

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.ArtinSchreierReduction

variable {C : Type u} [Field C] [IsAlgClosed C] {p : ℕ} [hp : Fact p.Prime] [CharP C p]

theorem eq_of_pow_pow_eq {j : ℕ} {a b : C} (h : a ^ p ^ j = b ^ p ^ j) : a = b := by
  have : (a - b) ^ p ^ j = 0 := by rw [sub_pow_char_pow, h, sub_self]
  exact sub_eq_zero.mp (pow_eq_zero_iff (pow_ne_zero _ hp.out.ne_zero) |>.mp this)

variable (p) in
noncomputable def pPowRoot (j : ℕ) (x : C) : C :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq x (pow_pos hp.out.pos j))

theorem pPowRoot_pow_pow_eq_self (j : ℕ) (x : C) : pPowRoot p j x ^ p ^ j = x :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq x (pow_pos hp.out.pos j))

theorem pPowRoot_add (j : ℕ) (x y : C) : pPowRoot p j (x + y) = pPowRoot p j x + pPowRoot p j y :=
  eq_of_pow_pow_eq (by rw [pPowRoot_pow_pow_eq_self, add_pow_char_pow, pPowRoot_pow_pow_eq_self, pPowRoot_pow_pow_eq_self])

theorem pPowRoot_zero (j : ℕ) : pPowRoot p j (0 : C) = 0 :=
  eq_of_pow_pow_eq (by rw [pPowRoot_pow_pow_eq_self, zero_pow (pow_ne_zero _ hp.out.ne_zero)])

theorem pPowRoot_sub (j : ℕ) (x y : C) : pPowRoot p j (x - y) = pPowRoot p j x - pPowRoot p j y :=
  eq_of_pow_pow_eq (by rw [pPowRoot_pow_pow_eq_self, sub_pow_char_pow, pPowRoot_pow_pow_eq_self, pPowRoot_pow_pow_eq_self])

theorem pPowRoot_succ_pow (j : ℕ) (x : C) : pPowRoot p (j + 1) (x ^ p) = pPowRoot p j x :=
  eq_of_pow_pow_eq (j := j + 1) (by rw [pPowRoot_pow_pow_eq_self, pow_succ, pow_mul, pPowRoot_pow_pow_eq_self])

variable (p) in
noncomputable def artinSchreierRange (C : Type u) [Field C] [CharP C p] : AddSubgroup C[X] :=
  ((frobenius C[X] p : C[X] →+* C[X]).toAddMonoidHom - AddMonoidHom.id C[X]).range

theorem mem_artinSchreierRange_iff {Q : C[X]} : Q ∈ artinSchreierRange p C ↔ ∃ R : C[X], R ^ p - R = Q := by
  simp [artinSchreierRange, frobenius_def]

theorem pow_sub_self_mem_artinSchreierRange (R : C[X]) : R ^ p - R ∈ artinSchreierRange p C := mem_artinSchreierRange_iff.mpr ⟨R, rfl⟩

theorem C_mem_artinSchreierRange (a : C) : Polynomial.C a ∈ artinSchreierRange p C := by
  have hdeg : degree (X ^ p - X - Polynomial.C a : C[X]) ≠ 0 := by
    rw [sub_sub, degree_sub_eq_left_of_degree_lt] <;> rw [degree_X_pow]
    · exact_mod_cast hp.out.ne_zero
    · calc degree (X + Polynomial.C a) ≤ 1 := by
            refine (degree_add_le _ _).trans (max_le degree_X_le (degree_C_le.trans (by norm_num)))
        _ < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg
  simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hx
  exact mem_artinSchreierRange_iff.mpr ⟨Polynomial.C x, by rw [← C_pow, ← C_sub, hx]⟩

theorem monomial_pow_sub_monomial_mem_artinSchreierRange (i : ℕ) : ∀ (j : ℕ) (b : C), monomial (i * p ^ j) (b ^ p ^ j) - monomial i b ∈ artinSchreierRange p C := by
  intro j
  induction j with
  | zero => intro b; simp
  | succ j ih =>
    intro b
    have h1 : monomial (i * p ^ (j + 1)) (b ^ p ^ (j + 1)) = (monomial (i * p ^ j) (b ^ p ^ j)) ^ p := by
      rw [monomial_pow, pow_succ, ← mul_assoc, pow_mul]
    have := add_mem (pow_sub_self_mem_artinSchreierRange (p := p) (monomial (i * p ^ j) (b ^ p ^ j))) (ih b)
    rw [h1]; convert this using 1; abel

end Desingularization.SemistableReduction.ImmediateExtensions.ArtinSchreierReduction
