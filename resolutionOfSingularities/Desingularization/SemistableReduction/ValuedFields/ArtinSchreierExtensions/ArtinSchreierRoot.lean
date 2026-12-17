import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ValuedExtensionProperties
open Polynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.ArtinSchreierDecomposition

variable {C : Type u} [Field C] [IsAlgClosed C] {p : ℕ} [hp : Fact p.Prime] [CharP C p]

theorem frobenius_injective {j : ℕ} {a b : C} (h : a ^ p ^ j = b ^ p ^ j) : a = b := by
  have : (a - b) ^ p ^ j = 0 := by rw [sub_pow_char_pow, h, sub_self]
  exact sub_eq_zero.mp (pow_eq_zero_iff (pow_ne_zero _ hp.out.ne_zero) |>.mp this)

variable (p) in
noncomputable def root (j : ℕ) (x : C) : C :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq x (pow_pos hp.out.pos j))

theorem root_pow (j : ℕ) (x : C) : root p j x ^ p ^ j = x :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq x (pow_pos hp.out.pos j))

theorem root_add (j : ℕ) (x y : C) : root p j (x + y) = root p j x + root p j y :=
  frobenius_injective (by rw [root_pow, add_pow_char_pow, root_pow, root_pow])

theorem root_zero (j : ℕ) : root p j (0 : C) = 0 :=
  frobenius_injective (by rw [root_pow, zero_pow (pow_ne_zero _ hp.out.ne_zero)])

theorem root_sub (j : ℕ) (x y : C) : root p j (x - y) = root p j x - root p j y :=
  frobenius_injective (by rw [root_pow, sub_pow_char_pow, root_pow, root_pow])

theorem root_succ_pow (j : ℕ) (x : C) : root p (j + 1) (x ^ p) = root p j x :=
  frobenius_injective (j := j + 1) (by rw [root_pow, pow_succ, pow_mul, root_pow])

variable (p) in
noncomputable def polynomial (C : Type u) [Field C] [CharP C p] : AddSubgroup C[X] :=
  ((frobenius C[X] p : C[X] →+* C[X]).toAddMonoidHom - AddMonoidHom.id C[X]).range

theorem mem_iff {Q : C[X]} : Q ∈ polynomial p C ↔ ∃ R : C[X], R ^ p - R = Q := by
  simp [polynomial, frobenius_def]

theorem self_mem (R : C[X]) : R ^ p - R ∈ polynomial p C := mem_iff.mpr ⟨R, rfl⟩

theorem C_mem (a : C) : Polynomial.C a ∈ polynomial p C := by
  have hdeg : degree (X ^ p - X - Polynomial.C a : C[X]) ≠ 0 := by
    rw [sub_sub, degree_sub_eq_left_of_degree_lt] <;> rw [degree_X_pow]
    · exact_mod_cast hp.out.ne_zero
    · calc degree (X + Polynomial.C a) ≤ 1 := by
            refine (degree_add_le _ _).trans (max_le degree_X_le (degree_C_le.trans (by norm_num)))
        _ < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg
  simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hx
  exact mem_iff.mpr ⟨Polynomial.C x, by rw [← C_pow, ← C_sub, hx]⟩

theorem mono (i : ℕ) : ∀ (j : ℕ) (b : C), monomial (i * p ^ j) (b ^ p ^ j) - monomial i b ∈ polynomial p C := by
  intro j
  induction j with
  | zero => intro b; simp
  | succ j ih =>
    intro b
    have h1 : monomial (i * p ^ (j + 1)) (b ^ p ^ (j + 1)) = (monomial (i * p ^ j) (b ^ p ^ j)) ^ p := by
      rw [monomial_pow, pow_succ, ← mul_assoc, pow_mul]
    have := add_mem (self_mem (p := p) (monomial (i * p ^ j) (b ^ p ^ j))) (ih b)
    rw [h1]; convert this using 1; abel

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.ArtinSchreierDecomposition
