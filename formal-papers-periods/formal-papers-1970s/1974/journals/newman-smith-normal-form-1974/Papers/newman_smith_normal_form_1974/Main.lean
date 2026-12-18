/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

public section

namespace Papers.newman_smith_normal_form_1974

open Matrix
open scoped BigOperators

/-!
# The Smith Normal Form of a Partitioned Matrix (Newman, 1974)

Formalization of Morris Newman, "The Smith Normal Form of a Partitioned Matrix",
*Journal of Research of the National Bureau of Standards — B. Mathematical Sciences*,
Vol. 78B, No. 1, January–March 1974, pp. 3–6.

## Main declarations

* `MatrixEquiv`, `IsSmithDiag`, `IsSmithNormalForm`: unimodular equivalence and Smith normal form.
* `theorem1_snf_directSum`, `theorem1_snf_directSum_le`, `theorem1_snf_directSum_pid`:
  Theorem 1 (Equation (1)) for direct sums `A ⊕ B` with `(det A, det B) = 1`.
* `fromBlocks_unitriangular_mul`, `theorem2_equiv`, `theorem2_snf`, `theorem2_snf_of_factors`,
  `theorem2_snf_pid`: Equations (2)–(3) and Theorem 2 for block upper-triangular `[[A, T], [0, B]]`.
* `counterexample_without_coprime`, `counterexample_newman_p5`: failure of Theorem 2 without
  coprime determinants (minimal `2 × 2` witness and Newman's p. 5 witness).
* `snf_directSum_replicate`: Newman's p. 5 formula `S(A ⊕ ⋯ ⊕ A) = α₁ I_k ⊕ ⋯ ⊕ α_r I_k`.
* `theorem3_equiv`, `theorem3_snf_equiv`, `theorem3_snf_prod`, `theorem3_snf_pid`:
  Theorem 3 for general `t × t` block upper-triangular matrices.
-/

section Definitions

variable {R : Type*} [CommRing R]

/-- Two square matrices over `R` are unimodularly equivalent if `U * A * V = B` for
invertible matrices `U, V` over `R`. -/
@[expose, nolint defsWithUnderscore]
def MatrixEquiv {m : Type*} [Fintype m] [DecidableEq m] (A B : Matrix m m R) : Prop :=
  ∃ U V : Matrix m m R, IsUnit U ∧ IsUnit V ∧ U * A * V = B

/-- A diagonal vector `d : Fin n → R` is a Smith diagonal if `d i ∣ d j` whenever `i ≤ j`. -/
@[expose, nolint defsWithUnderscore]
def IsSmithDiag {n : ℕ} (d : Fin n → R) : Prop :=
  ∀ ⦃i j : Fin n⦄, i ≤ j → d i ∣ d j

/-- A vector `d : Fin n → R` is a Smith normal form (invariant factors) of `A` if `d` is
a Smith diagonal and `A` is unimodularly equivalent to `Matrix.diagonal d`. -/
@[expose, nolint defsWithUnderscore]
def IsSmithNormalForm {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (d : Fin n → R) : Prop :=
  IsSmithDiag d ∧ MatrixEquiv A (Matrix.diagonal d)

/-- Block matrix `fromBlocks A T C B` reindexed from `Fin r ⊕ Fin s` to `Fin (r + s)`. -/
@[expose, nolint defsWithUnderscore]
def fromBlocksFin {r s : ℕ} (A : Matrix (Fin r) (Fin r) R)
    (T : Matrix (Fin r) (Fin s) R) (C : Matrix (Fin s) (Fin r) R)
    (B : Matrix (Fin s) (Fin s) R) : Matrix (Fin (r + s)) (Fin (r + s)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A T C B)

/-- Direct sum `A ⊕ B` of two square matrices, indexed by `Fin (r + s)`. -/
@[expose, nolint defsWithUnderscore]
def directSum2 {r s : ℕ} (A : Matrix (Fin r) (Fin r) R)
    (B : Matrix (Fin s) (Fin s) R) : Matrix (Fin (r + s)) (Fin (r + s)) R :=
  fromBlocksFin A 0 0 B

/-- Right-aligned identity padding of a diagonal `d : Fin m → R` into `Fin N` (`m ≤ N`):
entries `< N - m` are `1`, and entries `≥ N - m` are `d (i - (N - m))`.
This represents the diagonal of `S(I_{N - m} ⊕ A)`. -/
@[expose, nolint defsWithUnderscore]
def rightPadDiagTo (N : ℕ) {m : ℕ} (hm : m ≤ N) (d : Fin m → R) (i : Fin N) : R :=
  if h : N - m ≤ i.val then d ⟨i.val - (N - m), by omega⟩ else 1

/-- The Smith normal form diagonal of `A ⊕ B` when `det A` and `det B` are coprime,
corresponding to equation (1) and `S(I_s ⊕ A) S(I_r ⊕ B)` in Theorem 1. -/
@[expose, nolint defsWithUnderscore]
def smithProdDiag {r s : ℕ} (α : Fin r → R) (β : Fin s → R) (i : Fin (r + s)) : R :=
  rightPadDiagTo (r + s) (Nat.le_add_right r s) α i *
    rightPadDiagTo (r + s) (Nat.le_add_left s r) β i

/-- The `i`-th square diagonal block `M_{ii}` of a partitioned matrix indexed by
`Σ i : Fin t, Fin (n i)`. -/
@[expose, nolint defsWithUnderscore]
def diagBlock {t : ℕ} {n : Fin t → ℕ}
    (M : Matrix (Σ i : Fin t, Fin (n i)) (Σ i : Fin t, Fin (n i)) R)
    (i : Fin t) : Matrix (Fin (n i)) (Fin (n i)) R :=
  fun a b => M ⟨i, a⟩ ⟨i, b⟩

/-- The trailing `(t × t)` block submatrix obtained by removing the first block row and
column from a partitioned matrix on `Fin (t + 1)`. -/
@[expose, nolint defsWithUnderscore]
def tailBlock {t : ℕ} {n : Fin (t + 1) → ℕ}
    (M : Matrix (Σ i : Fin (t + 1), Fin (n i)) (Σ i : Fin (t + 1), Fin (n i)) R) :
    Matrix (Σ i : Fin t, Fin (n i.succ)) (Σ i : Fin t, Fin (n i.succ)) R :=
  fun p q => M ⟨p.1.succ, p.2⟩ ⟨q.1.succ, q.2⟩

/-- Equivalence splitting the first block off `Σ i : Fin (t + 1), Fin (n i)`. -/
@[expose, nolint defsWithUnderscore]
def sigmaFinSuccEquiv {t : ℕ} (n : Fin (t + 1) → ℕ) :
    (Σ i : Fin (t + 1), Fin (n i)) ≃ Fin (n 0) ⊕ (Σ i : Fin t, Fin (n i.succ)) where
  toFun p := Fin.cases (fun a => Sum.inl a) (fun i a => Sum.inr ⟨i, a⟩) p.1 p.2
  invFun s := Sum.elim (fun a => ⟨0, a⟩) (fun q => ⟨q.1.succ, q.2⟩) s
  left_inv p := by
    rcases p with ⟨i, a⟩
    refine Fin.cases ?_ ?_ i a <;> intros <;> rfl
  right_inv s := by
    rcases s with a | ⟨i, a⟩ <;> rfl

/-- Canonical equivalence from `Σ i : Fin t, Fin (n i)` to `Fin (∑ i : Fin t, n i)`. -/
@[expose, nolint defsWithUnderscore]
def sigmaFinEquiv : ∀ {t : ℕ} (n : Fin t → ℕ),
    (Σ i : Fin t, Fin (n i)) ≃ Fin (∑ i : Fin t, n i)
  | 0, n =>
      (Equiv.equivOfIsEmpty (Σ i : Fin 0, Fin (n i)) (Fin 0)).trans (finCongr (by simp))
  | t + 1, n =>
      (sigmaFinSuccEquiv n).trans
        ((Equiv.sumCongr (Equiv.refl _) (sigmaFinEquiv (n ∘ Fin.succ))).trans
          (finSumFinEquiv.trans (finCongr (Fin.sum_univ_succ n).symm)))

/-- Reindex a partitioned matrix on `Σ i : Fin t, Fin (n i)` to `Fin (∑ i, n i)`. -/
@[expose, nolint defsWithUnderscore]
def reindexToFin {t : ℕ} (n : Fin t → ℕ)
    (M : Matrix (Σ i : Fin t, Fin (n i)) (Σ i : Fin t, Fin (n i)) R) :
    Matrix (Fin (∑ i : Fin t, n i)) (Fin (∑ i : Fin t, n i)) R :=
  Matrix.reindex (sigmaFinEquiv n) (sigmaFinEquiv n) M

/-- Pointwise product of the right-aligned padded Smith diagonals of the blocks `M_{ii}`,
representing `S(M_{11} ⊕ I) S(I ⊕ M_{22} ⊕ I) ⋯ S(I ⊕ M_{tt})` in Theorem 3. -/
@[expose, nolint defsWithUnderscore]
def blockSmithProdDiag {t : ℕ} (n : Fin t → ℕ) (d : ∀ i : Fin t, Fin (n i) → R)
    (k : Fin (∑ i : Fin t, n i)) : R :=
  ∏ i : Fin t,
    rightPadDiagTo (∑ j : Fin t, n j)
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      (d i) k

/-- Diagonal of `α₁ I_k ⊕ α₂ I_k ⊕ ⋯ ⊕ α_r I_k` (`k` replicas of each invariant factor `α_i`),
corresponding to Newman (1974, p. 5) for the `k`-fold direct sum `A ⊕ ⋯ ⊕ A`. -/
@[expose, nolint defsWithUnderscore]
def replicateSmithDiag {r k : ℕ} (α : Fin r → R) (p : Fin (r * k)) : R :=
  α ⟨p.val / k, Nat.div_lt_of_lt_mul (Nat.mul_comm r k ▸ p.isLt)⟩

end Definitions

section BasicLemmas

variable {R : Type*} [CommRing R]

/-- Reflexivity of unimodular matrix equivalence. -/
lemma matrixEquiv_refl {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m R) :
    MatrixEquiv A A :=
  ⟨1, 1, isUnit_one, isUnit_one, by simp⟩

/-- Symmetry of unimodular matrix equivalence. -/
lemma matrixEquiv_symm {m : Type*} [Fintype m] [DecidableEq m] {A B : Matrix m m R}
    (h : MatrixEquiv A B) : MatrixEquiv B A := by
  rcases h with ⟨U, V, ⟨u, rfl⟩, ⟨v, rfl⟩, rfl⟩
  exact ⟨↑u⁻¹, ↑v⁻¹, (u⁻¹).isUnit, (v⁻¹).isUnit, by simp [mul_assoc]⟩

/-- Transitivity of unimodular matrix equivalence. -/
lemma matrixEquiv_trans {m : Type*} [Fintype m] [DecidableEq m] {A B C : Matrix m m R}
    (h₁ : MatrixEquiv A B) (h₂ : MatrixEquiv B C) : MatrixEquiv A C := by
  rcases h₁ with ⟨U₁, V₁, hU₁, hV₁, rfl⟩
  rcases h₂ with ⟨U₂, V₂, hU₂, hV₂, rfl⟩
  exact ⟨U₂ * U₁, V₁ * V₂, hU₂.mul hU₁, hV₁.mul hV₂, by simp [Matrix.mul_assoc]⟩

/-- Unimodular equivalence is preserved by simultaneous row/column reindexing. -/
lemma matrixEquiv_reindex {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) {A B : Matrix m m R} (h : MatrixEquiv A B) :
    MatrixEquiv (A.reindex e e) (B.reindex e e) := by
  rcases h with ⟨U, V, hU, hV, rfl⟩
  refine ⟨U.reindex e e, V.reindex e e, ?_, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self]
    exact (Matrix.isUnit_iff_isUnit_det U).mp hU
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self]
    exact (Matrix.isUnit_iff_isUnit_det V).mp hV
  · have hmul : ∀ X Y : Matrix m m R, X.reindex e e * Y.reindex e e = (X * Y).reindex e e := by
      intro X Y
      ext i j
      simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp e.symm (fun k => X (e.symm i) k * Y k (e.symm j))
    rw [hmul, hmul]

/-- Unimodular equivalence is invariant under simultaneous row/column reindexing. -/
lemma matrixEquiv_reindex_iff {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) (A B : Matrix m m R) :
    MatrixEquiv (A.reindex e e) (B.reindex e e) ↔ MatrixEquiv A B := by
  refine ⟨fun h => ?_, matrixEquiv_reindex e⟩
  simpa [Matrix.reindex_apply] using matrixEquiv_reindex e.symm h

/-- Unimodular equivalence preserves block-diagonal composition of two blocks. -/
lemma matrixEquiv_fromBlocks_diag {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A A' : Matrix m m R} {B B' : Matrix n n R}
    (hA : MatrixEquiv A A') (hB : MatrixEquiv B B') :
    MatrixEquiv (Matrix.fromBlocks A 0 0 B) (Matrix.fromBlocks A' 0 0 B') := by
  rcases hA with ⟨U₁, V₁, hU₁, hV₁, hAA'⟩
  rcases hB with ⟨U₂, V₂, hU₂, hV₂, hBB'⟩
  refine ⟨Matrix.fromBlocks U₁ 0 0 U₂, Matrix.fromBlocks V₁ 0 0 V₂, ?_, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁]
    exact ((Matrix.isUnit_iff_isUnit_det U₁).mp hU₁).mul ((Matrix.isUnit_iff_isUnit_det U₂).mp hU₂)
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁]
    exact ((Matrix.isUnit_iff_isUnit_det V₁).mp hV₁).mul ((Matrix.isUnit_iff_isUnit_det V₂).mp hV₂)
  · simp [Matrix.fromBlocks_multiply, hAA', hBB']

/-- Unimodular equivalence preserves `blockDiagonal` over a finite index type. -/
lemma matrixEquiv_blockDiagonal {o m : Type*} [Fintype o] [DecidableEq o]
    [Fintype m] [DecidableEq m] {M N : o → Matrix m m R}
    (h : ∀ i, MatrixEquiv (M i) (N i)) :
    MatrixEquiv (Matrix.blockDiagonal M) (Matrix.blockDiagonal N) := by
  choose U V hU hV hUV using h
  refine ⟨Matrix.blockDiagonal U, Matrix.blockDiagonal V, ?_, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_blockDiagonal]
    exact Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun i _ =>
      (Matrix.isUnit_iff_isUnit_det _).mp (hU i)
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_blockDiagonal]
    exact Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun i _ =>
      (Matrix.isUnit_iff_isUnit_det _).mp (hV i)
  · rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
    exact congrArg Matrix.blockDiagonal (funext hUV)

/-- Unimodularly equivalent matrices have determinants differing by a unit. -/
lemma exists_unit_mul_det_of_matrixEquiv {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m R} (h : MatrixEquiv A B) :
    ∃ u : Rˣ, B.det = (u : R) * A.det := by
  rcases h with ⟨U, V, hU, hV, rfl⟩
  rcases (Matrix.isUnit_iff_isUnit_det U).mp hU with ⟨u, hu⟩
  rcases (Matrix.isUnit_iff_isUnit_det V).mp hV with ⟨v, hv⟩
  refine ⟨u * v, ?_⟩
  simp only [Matrix.det_mul, Units.val_mul, hu, hv]
  ring

/-- Permuting the entries of a diagonal matrix via an equivalence preserves equivalence. -/
lemma matrixEquiv_diagonal_comp_equiv {m n : Type*} [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (d : n → R) :
    MatrixEquiv ((Matrix.diagonal (d ∘ e)).reindex e e) (Matrix.diagonal d) := by
  have h : (Matrix.diagonal (d ∘ e)).reindex e e = Matrix.diagonal d := by
    ext i j
    simp [Matrix.reindex_apply, Matrix.diagonal_apply]
  rw [h]
  exact matrixEquiv_refl _

/-- Permuting the entries of a diagonal matrix on the same index type preserves equivalence. -/
lemma matrixEquiv_diagonal_perm {m : Type*} [Fintype m] [DecidableEq m]
    (e : Equiv.Perm m) (d : m → R) :
    MatrixEquiv (Matrix.diagonal d) (Matrix.diagonal (d ∘ e)) := by
  let U : Matrix m m R := fun i j => if e i = j then 1 else 0
  let V : Matrix m m R := fun i j => if i = e j then 1 else 0
  have hUV : U * V = 1 := by
    ext i k
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp [U, V]
  have hVU : V * U = 1 := by
    ext i k
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp [U, V, ← e.eq_symm_apply, ← e.symm_apply_eq]
  refine ⟨U, V, ⟨⟨U, V, hUV, hVU⟩, rfl⟩, ⟨⟨V, U, hVU, hUV⟩, rfl⟩, ?_⟩
  ext i k
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.diagonal_mul, Matrix.diagonal_apply, Function.comp_apply]
  simp only [U, V, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, e.injective.eq_iff]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- Equivalent matrices have the same Smith normal forms. -/
lemma isSmithNormalForm_iff_of_matrixEquiv {n : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (h : MatrixEquiv A B) (d : Fin n → R) :
    IsSmithNormalForm A d ↔ IsSmithNormalForm B d :=
  ⟨fun ⟨hd, hA⟩ => ⟨hd, matrixEquiv_trans (matrixEquiv_symm h) hA⟩,
   fun ⟨hd, hB⟩ => ⟨hd, matrixEquiv_trans h hB⟩⟩

/-- Pointwise product of two Smith diagonals is a Smith diagonal. -/
lemma isSmithDiag_mul {n : ℕ} {d₁ d₂ : Fin n → R}
    (h₁ : IsSmithDiag d₁) (h₂ : IsSmithDiag d₂) :
    IsSmithDiag (fun i => d₁ i * d₂ i) :=
  fun _ _ hij => mul_dvd_mul (h₁ hij) (h₂ hij)

/-- Finite pointwise product of Smith diagonals is a Smith diagonal. -/
lemma isSmithDiag_finset_prod {ι : Type*} {n : ℕ} (s : Finset ι) (d : ι → Fin n → R)
    (h : ∀ a ∈ s, IsSmithDiag (d a)) :
    IsSmithDiag (fun i => ∏ a ∈ s, d a i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro i j _
    simp
  | @insert a s ha ih =>
    have h_eq : (fun i => ∏ b ∈ insert a s, d b i) = fun i => d a i * ∏ b ∈ s, d b i := by
      funext i
      exact Finset.prod_insert ha
    rw [h_eq]
    exact isSmithDiag_mul (h a (Finset.mem_insert_self a s))
      (ih (fun b hb => h b (Finset.mem_insert_of_mem hb)))

/-- Right-aligned identity padding preserves the Smith diagonal divisibility chain. -/
lemma isSmithDiag_rightPadDiagTo {N m : ℕ} (hm : m ≤ N) {d : Fin m → R}
    (hd : IsSmithDiag d) : IsSmithDiag (rightPadDiagTo N hm d) := by
  intro i j hij
  simp only [rightPadDiagTo]
  split_ifs with hi hj
  · exact hd (Fin.mk_le_mk.mpr (by omega))
  · omega
  · exact one_dvd _
  · exact one_dvd _

/-- If `A` and `B` have coprime determinants and Smith normal forms `α` and `β`,
then every invariant factor `α i` is coprime to every invariant factor `β j`. -/
lemma isCoprime_smith_entries {r s : ℕ} (A : Matrix (Fin r) (Fin r) R)
    (B : Matrix (Fin s) (Fin s) R) (α : Fin r → R) (β : Fin s → R)
    (hA : IsSmithNormalForm A α) (hB : IsSmithNormalForm B β)
    (hcop : IsCoprime A.det B.det) (i : Fin r) (j : Fin s) :
    IsCoprime (α i) (β j) := by
  have hα : α i ∣ A.det := by
    obtain ⟨u, hu⟩ := exists_unit_mul_det_of_matrixEquiv hA.2
    have hd : α i ∣ ∏ k, α k := Finset.dvd_prod_of_mem α (Finset.mem_univ i)
    rw [← Matrix.det_diagonal, hu] at hd
    rcases hd with ⟨c, hc⟩
    refine ⟨(u⁻¹ : Rˣ) * c, ?_⟩
    calc A.det = (u⁻¹ : Rˣ) * ((u : R) * A.det) := by simp
      _ = (u⁻¹ : Rˣ) * (α i * c) := by rw [hc]
      _ = α i * ((u⁻¹ : Rˣ) * c) := by ring
  have hβ : β j ∣ B.det := by
    obtain ⟨v, hv⟩ := exists_unit_mul_det_of_matrixEquiv hB.2
    have hd : β j ∣ ∏ k, β k := Finset.dvd_prod_of_mem β (Finset.mem_univ j)
    rw [← Matrix.det_diagonal, hv] at hd
    rcases hd with ⟨c, hc⟩
    refine ⟨(v⁻¹ : Rˣ) * c, ?_⟩
    calc B.det = (v⁻¹ : Rˣ) * ((v : R) * B.det) := by simp
      _ = (v⁻¹ : Rˣ) * (β j * c) := by rw [hc]
      _ = β j * ((v⁻¹ : Rˣ) * c) := by ring
  rcases hcop with ⟨x, y, hxy⟩
  rcases hα with ⟨a, ha⟩
  rcases hβ with ⟨b, hb⟩
  refine ⟨x * a, y * b, ?_⟩
  rw [ha, hb] at hxy
  linear_combination hxy

end BasicLemmas

section Theorem1

variable {R : Type*} [CommRing R]

/-- A `2 × 2` diagonal matrix with coprime entries `a, b` is unimodularly equivalent to
`diag(1, a * b)`. -/
lemma matrixEquiv_diagonal_pair_of_isCoprime {a b : R} (h : IsCoprime a b) :
    MatrixEquiv (Matrix.diagonal ![a, b]) (Matrix.diagonal ![1, a * b]) := by
  rcases h with ⟨x, y, hxy⟩
  refine ⟨!![x, y; -b, a], !![1, -(y * b); 1, x * a], ?_, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : (!![x, y; -b, a] : Matrix (Fin 2) (Fin 2) R).det = 1 := by
      simp only [Matrix.det_fin_two_of]
      linear_combination hxy
    rw [hdet]
    exact isUnit_one
  · rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : (!![1, -(y * b); 1, x * a] : Matrix (Fin 2) (Fin 2) R).det = 1 := by
      simp only [Matrix.det_fin_two_of]
      linear_combination hxy
    rw [hdet]
    exact isUnit_one
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal]
    · linear_combination hxy
    · ring
    · ring
    · linear_combination a * b * hxy

/-- Equation (1) piecewise evaluation of `smithProdDiag α β` when `r ≤ s`:
the first `r` entries are `1`. -/
lemma smithProdDiag_apply_lt {r s : ℕ} (hrs : r ≤ s) (α : Fin r → R) (β : Fin s → R)
    (i : Fin (r + s)) (hi : i.val < r) :
    smithProdDiag α β i = 1 := by
  unfold smithProdDiag rightPadDiagTo
  have h1 : ¬ (r + s - r ≤ i.val) := by omega
  have h2 : ¬ (r + s - s ≤ i.val) := by omega
  rw [dite_eq_right h1, dite_eq_right h2, mul_one]

/-- Equation (1) piecewise evaluation of `smithProdDiag α β` when `r ≤ s`:
entries `r ≤ i < s` are `β (i - r)`. -/
lemma smithProdDiag_apply_mid {r s : ℕ} (_hrs : r ≤ s) (α : Fin r → R) (β : Fin s → R)
    (i : Fin (r + s)) (hi₁ : r ≤ i.val) (hi₂ : i.val < s) :
    smithProdDiag α β i = β ⟨i.val - r, by omega⟩ := by
  unfold smithProdDiag rightPadDiagTo
  rw [dite_eq_right (by omega), dite_eq_left (by omega), one_mul]
  congr 1
  ext
  dsimp
  omega

/-- Equation (1) piecewise evaluation of `smithProdDiag α β` when `r ≤ s`:
entries `s ≤ i < r + s` are `α (i - s) * β (i - r)`. -/
lemma smithProdDiag_apply_ge {r s : ℕ} (hrs : r ≤ s) (α : Fin r → R) (β : Fin s → R)
    (i : Fin (r + s)) (hi : s ≤ i.val) :
    smithProdDiag α β i = α ⟨i.val - s, by omega⟩ * β ⟨i.val - r, by omega⟩ := by
  unfold smithProdDiag rightPadDiagTo
  rw [dite_eq_left (by omega), dite_eq_left (by omega)]
  congr 1 <;> congr 1 <;> ext <;> dsimp only <;> omega

/-- Factorization `diag(smithProdDiag α β) = diag(rightPadDiagTo α) * diag(rightPadDiagTo β)`,
corresponding to `S(A ⊕ B) = S(I_s ⊕ A) S(I_r ⊕ B)` in the proof of Theorem 1. -/
lemma diagonal_smithProdDiag_eq_mul {r s : ℕ} (α : Fin r → R) (β : Fin s → R) :
    Matrix.diagonal (smithProdDiag α β) =
      Matrix.diagonal (rightPadDiagTo (r + s) (Nat.le_add_right r s) α) *
        Matrix.diagonal (rightPadDiagTo (r + s) (Nat.le_add_left s r) β) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [smithProdDiag]
  · simp [h]

/-- Direct sum `I_s ⊕ A` has Smith normal form `rightPadDiagTo (r + s) _ α` (reindexed to
`Fin (r + s)`). -/
lemma isSmithNormalForm_identity_directSum {r s : ℕ} (A : Matrix (Fin r) (Fin r) R)
    (α : Fin r → R) (hA : IsSmithNormalForm A α) :
    IsSmithNormalForm
      (Matrix.reindex (finCongr (Nat.add_comm s r)) (finCongr (Nat.add_comm s r))
        (directSum2 (1 : Matrix (Fin s) (Fin s) R) A))
      (rightPadDiagTo (r + s) (Nat.le_add_right r s) α) := by
  refine ⟨isSmithDiag_rightPadDiagTo (Nat.le_add_right r s) hA.1, ?_⟩
  have heq :
      Matrix.reindex (finCongr (Nat.add_comm s r)) (finCongr (Nat.add_comm s r))
        (directSum2 (1 : Matrix (Fin s) (Fin s) R) (Matrix.diagonal α)) =
      Matrix.diagonal (rightPadDiagTo (r + s) (Nat.le_add_right r s) α) := by
    have hsymm : ∀ k : Fin (r + s),
        finSumFinEquiv.symm ((finCongr (Nat.add_comm s r)).symm k) =
          if h : k.val < s then Sum.inl ⟨k.val, h⟩ else Sum.inr ⟨k.val - s, by omega⟩ := by
      intro k
      rw [Equiv.symm_apply_eq]
      split_ifs with h
      · ext; simp
      · ext; simp; omega
    ext i j
    simp only [directSum2, fromBlocksFin, Matrix.reindex_apply, Matrix.submatrix_apply, hsymm]
    split_ifs with hi hj
    · by_cases hij : i = j
      · subst hij
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.one_apply_eq, Matrix.diagonal_apply_eq,
          rightPadDiagTo]
        rw [dite_eq_right (by omega)]
      · simp only [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_ne _ hij]
        rw [Matrix.one_apply_ne]
        intro h
        exact hij (Fin.ext (Fin.mk.inj h))
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      rw [Matrix.diagonal_apply_ne]
      intro h
      subst h
      omega
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      rw [Matrix.diagonal_apply_ne]
      intro h
      subst h
      omega
    · by_cases hij : i = j
      · subst hij
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply_eq, rightPadDiagTo]
        rw [dite_eq_left (by omega)]
        congr 1
        ext
        dsimp
        omega
      · simp only [Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply_ne _ hij]
        rw [Matrix.diagonal_apply_ne]
        intro h
        apply hij
        ext
        have := congrArg Fin.val h
        dsimp at this
        omega
  rw [← heq]
  exact matrixEquiv_reindex (finCongr (Nat.add_comm s r))
    (matrixEquiv_reindex finSumFinEquiv
      (matrixEquiv_fromBlocks_diag (matrixEquiv_refl (1 : Matrix (Fin s) (Fin s) R)) hA.2))

/-- Merging two diagonal matrices with pairwise coprime entries (`r ≤ s`) yields
`Matrix.diagonal (smithProdDiag α β)`. -/
lemma matrixEquiv_directSum2_diagonal_of_le {r s : ℕ} (hrs : r ≤ s)
    (α : Fin r → R) (β : Fin s → R) (hcop : ∀ i j, IsCoprime (α i) (β j)) :
    MatrixEquiv (directSum2 (Matrix.diagonal α) (Matrix.diagonal β))
      (Matrix.diagonal (smithProdDiag α β)) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let M : Fin r → Matrix (Fin 2) (Fin 2) R :=
    fun i => Matrix.diagonal ![α i, β ⟨s - r + i.val, by omega⟩]
  let N : Fin r → Matrix (Fin 2) (Fin 2) R :=
    fun i => Matrix.diagonal ![1, α i * β ⟨s - r + i.val, by omega⟩]
  let D₀ : Matrix (Fin (s - r)) (Fin (s - r)) R :=
    Matrix.diagonal (fun k => β ⟨k.val, by omega⟩)
  have hMN : ∀ i : Fin r, MatrixEquiv (M i) (N i) :=
    fun i => matrixEquiv_diagonal_pair_of_isCoprime (hcop i ⟨s - r + i.val, by omega⟩)
  have hmid :
      MatrixEquiv (Matrix.fromBlocks D₀ 0 0 (Matrix.blockDiagonal M))
        (Matrix.fromBlocks D₀ 0 0 (Matrix.blockDiagonal N)) :=
    matrixEquiv_fromBlocks_diag (matrixEquiv_refl D₀) (matrixEquiv_blockDiagonal hMN)
  let f₁ : Fin (s - r) ⊕ (Fin 2 × Fin r) → R := Sum.elim
    (fun k => β ⟨k.val, by omega⟩)
    (fun p => ![α p.2, β ⟨s - r + p.2.val, by omega⟩] p.1)
  let f₂ : Fin (s - r) ⊕ (Fin 2 × Fin r) → R := Sum.elim
    (fun k => β ⟨k.val, by omega⟩)
    (fun p => ![1, α p.2 * β ⟨s - r + p.2.val, by omega⟩] p.1)
  have hM_diag : Matrix.fromBlocks D₀ 0 0 (Matrix.blockDiagonal M) = Matrix.diagonal f₁ := by
    ext x y
    rcases x with k₁ | ⟨a, i⟩ <;> rcases y with k₂ | ⟨b, j⟩
    · simp [D₀, f₁, Matrix.diagonal]
    · simp [Matrix.diagonal]
    · simp [Matrix.diagonal]
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.blockDiagonal_apply, M, Matrix.diagonal, f₁]
      by_cases hij : i = j
      · subst hij
        by_cases hab : a = b <;> simp [hab]
      · simp [hij]
  have hN_diag : Matrix.fromBlocks D₀ 0 0 (Matrix.blockDiagonal N) = Matrix.diagonal f₂ := by
    ext x y
    rcases x with k₁ | ⟨a, i⟩ <;> rcases y with k₂ | ⟨b, j⟩
    · simp [D₀, f₂, Matrix.diagonal]
    · simp [Matrix.diagonal]
    · simp [Matrix.diagonal]
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.blockDiagonal_apply, N, Matrix.diagonal, f₂]
      by_cases hij : i = j
      · subst hij
        by_cases hab : a = b <;> simp [hab]
      · simp [hij]
  rw [hM_diag, hN_diag] at hmid
  let e₁' : Fin (s - r) ⊕ (Fin 2 × Fin r) ≃ Fin r ⊕ Fin s :=
    { toFun := Sum.elim
        (fun k => Sum.inr ⟨k.val, by omega⟩)
        (fun p => if p.1 = 0 then Sum.inl p.2 else Sum.inr ⟨s - r + p.2.val, by omega⟩)
      invFun := Sum.elim
        (fun i => Sum.inr (0, i))
        (fun j =>
          if h : j.val < s - r then Sum.inl ⟨j.val, h⟩
          else Sum.inr (1, ⟨j.val - (s - r), by omega⟩))
      left_inv := by
        rintro (k | ⟨a, i⟩)
        · simp [k.isLt]
        · fin_cases a
          · simp
          · simp only [Sum.elim_inr, Fin.mk_one, h10, ↓reduceIte,
              Nat.not_lt.mpr (Nat.le_add_right (s - r) i.val), ↓reduceDIte]
            congr 2
            ext
            dsimp
            omega
      right_inv := by
        rintro (i | j)
        · simp
        · by_cases h : j.val < s - r
          · simp [h]
          · simp only [Sum.elim_inr, h, ↓reduceDIte, h10, ↓reduceIte]
            congr 1
            ext
            dsimp
            omega }
  let e₁ : Fin (s - r) ⊕ (Fin 2 × Fin r) ≃ Fin (r + s) := e₁'.trans finSumFinEquiv
  let e₂ : Fin (s - r) ⊕ (Fin 2 × Fin r) ≃ Fin (r + s) :=
    { toFun := Sum.elim
        (fun k => ⟨r + k.val, by omega⟩)
        (fun p => if p.1 = 0 then ⟨p.2.val, by omega⟩ else ⟨s + p.2.val, by omega⟩)
      invFun := fun i =>
        if h₁ : i.val < r then Sum.inr (0, ⟨i.val, h₁⟩)
        else if h₂ : i.val < s then Sum.inl ⟨i.val - r, by omega⟩
        else Sum.inr (1, ⟨i.val - s, by omega⟩)
      left_inv := by
        rintro (k | ⟨a, i⟩)
        · have h1 : ¬ (r + k.val < r) := by omega
          have h2 : r + k.val < s := by omega
          simp only [Sum.elim_inl, h1, ↓reduceDIte, h2]
          congr 1
          ext
          dsimp
          omega
        · fin_cases a
          · simp [i.isLt]
          · have h1 : ¬ (s + i.val < r) := by omega
            have h2 : ¬ (s + i.val < s) := by omega
            simp only [Sum.elim_inr, Fin.mk_one, h10, ↓reduceIte, h1, ↓reduceDIte, h2]
            congr 2
            ext
            dsimp
            omega
      right_inv := by
        intro i
        by_cases h₁ : i.val < r
        · simp [h₁]
        · by_cases h₂ : i.val < s
          · simp only [h₁, ↓reduceDIte, h₂, Sum.elim_inl]
            ext
            dsimp
            omega
          · simp only [h₁, ↓reduceDIte, h₂, Sum.elim_inr, h10, ↓reduceIte]
            ext
            dsimp
            omega }
  have hdirect : directSum2 (Matrix.diagonal α) (Matrix.diagonal β) =
      Matrix.diagonal (Sum.elim α β ∘ finSumFinEquiv.symm) := by
    ext i j
    simp only [directSum2, fromBlocksFin, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.diagonal_apply, Function.comp_apply]
    rcases hi : finSumFinEquiv.symm i with a | b <;> rcases hj : finSumFinEquiv.symm j with a' | b'
    · have hij : (i = j) ↔ (a = a') := by
        rw [← finSumFinEquiv.symm.injective.eq_iff, hi, hj, Sum.inl.injEq]
      by_cases h : i = j
      · simp [h, hij.mp h]
      · simp [h, mt hij.mpr h]
    · have hij : i ≠ j := by
        intro h; rw [h, hj] at hi; cases hi
      simp [hij]
    · have hij : i ≠ j := by
        intro h; rw [h, hj] at hi; cases hi
      simp [hij]
    · have hij : (i = j) ↔ (b = b') := by
        rw [← finSumFinEquiv.symm.injective.eq_iff, hi, hj, Sum.inr.injEq]
      by_cases h : i = j
      · simp [h, hij.mp h]
      · simp [h, mt hij.mpr h]
  have hf₁ : f₁ = (Sum.elim α β ∘ finSumFinEquiv.symm) ∘ e₁ := by
    ext x
    simp only [Function.comp_apply, e₁, Equiv.trans_apply, Equiv.symm_apply_apply]
    rcases x with k | ⟨a, i⟩
    · simp [f₁, e₁']
    · fin_cases a <;> simp [f₁, e₁', h10]
  have hf₂ : f₂ = smithProdDiag α β ∘ e₂ := by
    ext x
    rcases x with k | ⟨a, i⟩
    · simp only [f₂, Sum.elim_inl, Function.comp_apply, e₂, Equiv.coe_fn_mk]
      symm
      rw [smithProdDiag_apply_mid hrs α β ⟨r + k.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
      congr 1
      ext
      dsimp
      omega
    · fin_cases a
      · simp only [f₂, Sum.elim_inr, Fin.zero_eta, Matrix.cons_val_zero, Function.comp_apply, e₂,
          Equiv.coe_fn_mk, ↓reduceIte]
        symm
        exact smithProdDiag_apply_lt hrs α β ⟨i.val, by omega⟩ i.isLt
      · simp only [f₂, Sum.elim_inr, Fin.mk_one, Matrix.cons_val_one,
          Function.comp_apply, e₂, Equiv.coe_fn_mk, h10, ↓reduceIte]
        symm
        rw [smithProdDiag_apply_ge hrs α β ⟨s + i.val, by omega⟩ (by dsimp; omega)]
        congr 1
        · congr 1; ext; dsimp; omega
        · congr 1; ext; dsimp; omega
  have h1 : MatrixEquiv (directSum2 (Matrix.diagonal α) (Matrix.diagonal β))
      ((Matrix.diagonal f₁).reindex e₁ e₁) := by
    rw [hdirect, hf₁]
    exact matrixEquiv_symm (matrixEquiv_diagonal_comp_equiv e₁ _)
  have h2 : MatrixEquiv ((Matrix.diagonal f₁).reindex e₁ e₁)
      ((Matrix.diagonal f₂).reindex e₁ e₁) :=
    matrixEquiv_reindex e₁ hmid
  have h3_eq : (Matrix.diagonal f₂).reindex e₁ e₁ =
      Matrix.diagonal (smithProdDiag α β ∘ (e₁.symm.trans e₂)) := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply,
      Function.comp_apply, Equiv.trans_apply, hf₂]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have h3 : MatrixEquiv ((Matrix.diagonal f₂).reindex e₁ e₁)
      (Matrix.diagonal (smithProdDiag α β)) := by
    rw [h3_eq]
    exact matrixEquiv_symm (matrixEquiv_diagonal_perm (e₁.symm.trans e₂) (smithProdDiag α β))
  exact matrixEquiv_trans h1 (matrixEquiv_trans h2 h3)

/-- Swapping the order of a direct sum of two matrices preserves equivalence up to `finCongr`. -/
lemma matrixEquiv_directSum2_comm {r s : ℕ}
    (A : Matrix (Fin r) (Fin r) R) (B : Matrix (Fin s) (Fin s) R) :
    MatrixEquiv (directSum2 A B)
      (Matrix.reindex (finCongr (Nat.add_comm s r)) (finCongr (Nat.add_comm s r))
        (directSum2 B A)) := by
  let e : Equiv.Perm (Fin (r + s)) :=
    ((finCongr (Nat.add_comm s r)).symm.trans finSumFinEquiv.symm).trans
      ((Equiv.sumComm (Fin s) (Fin r)).trans finSumFinEquiv)
  let U : Matrix (Fin (r + s)) (Fin (r + s)) R := (1 : Matrix _ _ R).submatrix e id
  let U' : Matrix (Fin (r + s)) (Fin (r + s)) R := (1 : Matrix _ _ R).submatrix e.symm id
  let V : Matrix (Fin (r + s)) (Fin (r + s)) R := (1 : Matrix _ _ R).submatrix id e
  let V' : Matrix (Fin (r + s)) (Fin (r + s)) R := (1 : Matrix _ _ R).submatrix id e.symm
  refine ⟨U, V, ?_, ?_, ?_⟩
  · exact ⟨⟨U, U',
      by ext i j; simp only [U, U', Matrix.mul_apply, Matrix.submatrix_apply, id_eq,
        Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, Equiv.symm_apply_apply],
      by ext i j; simp only [U, U', Matrix.mul_apply, Matrix.submatrix_apply, id_eq,
        Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, Equiv.apply_symm_apply]⟩, rfl⟩
  · exact ⟨⟨V, V',
      by ext i j; simp [V, V', Matrix.mul_apply, Matrix.one_apply],
      by ext i j; simp [V, V', Matrix.mul_apply, Matrix.one_apply]⟩, rfl⟩
  · ext i j
    simp only [U, V, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    simp only [directSum2, fromBlocksFin, Matrix.reindex_apply, Matrix.submatrix_apply, e,
      Equiv.trans_apply, Equiv.symm_apply_apply]
    rcases finSumFinEquiv.symm ((finCongr (Nat.add_comm s r)).symm i) with a | a <;>
      rcases finSumFinEquiv.symm ((finCongr (Nat.add_comm s r)).symm j) with b | b <;>
      simp

/-- Symmetry of `smithProdDiag` under swapping `α` and `β`. -/
lemma smithProdDiag_comm {r s : ℕ} (α : Fin r → R) (β : Fin s → R) (i : Fin (r + s)) :
    smithProdDiag α β i = smithProdDiag β α (finCongr (Nat.add_comm r s) i) := by
  simp only [smithProdDiag, rightPadDiagTo, finCongr_apply, Fin.val_cast]
  rw [mul_comm]
  congr 1 <;> split_ifs <;> first | rfl | omega | (congr 1; ext; dsimp; omega)

/-- Merging two diagonal matrices with pairwise coprime entries (for arbitrary `r, s`). -/
lemma matrixEquiv_directSum2_diagonal {r s : ℕ}
    (α : Fin r → R) (β : Fin s → R) (hcop : ∀ i j, IsCoprime (α i) (β j)) :
    MatrixEquiv (directSum2 (Matrix.diagonal α) (Matrix.diagonal β))
      (Matrix.diagonal (smithProdDiag α β)) := by
  rcases le_total r s with hrs | hsr
  · exact matrixEquiv_directSum2_diagonal_of_le hrs α β hcop
  · have h1 := matrixEquiv_directSum2_comm (Matrix.diagonal α) (Matrix.diagonal β)
    have h2 := matrixEquiv_reindex (finCongr (Nat.add_comm s r))
      (matrixEquiv_directSum2_diagonal_of_le hsr β α (fun j i => (hcop i j).symm))
    have h3 :
        Matrix.reindex (finCongr (Nat.add_comm s r)) (finCongr (Nat.add_comm s r))
          (Matrix.diagonal (smithProdDiag β α)) = Matrix.diagonal (smithProdDiag α β) := by
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply,
        Equiv.apply_eq_iff_eq]
      split_ifs with h
      · exact (smithProdDiag_comm α β i).symm
      · rfl
    rw [h3] at h2
    exact matrixEquiv_trans h1 h2

/-- **Theorem 1** (Newman 1974): If `(det A, det B) = 1`, `S(A) = diag(α)`, and `S(B) = diag(β)`,
then `S(A ⊕ B) = diag(smithProdDiag α β) = S(I_s ⊕ A) S(I_r ⊕ B)`. -/
theorem theorem1_snf_directSum {r s : ℕ} (A : Matrix (Fin r) (Fin r) R)
    (B : Matrix (Fin s) (Fin s) R) (α : Fin r → R) (β : Fin s → R)
    (hA : IsSmithNormalForm A α) (hB : IsSmithNormalForm B β)
    (hcop : IsCoprime A.det B.det) :
    IsSmithNormalForm (directSum2 A B) (smithProdDiag α β) := by
  refine ⟨?_, ?_⟩
  · exact isSmithDiag_mul
      (isSmithDiag_rightPadDiagTo (Nat.le_add_right r s) hA.1)
      (isSmithDiag_rightPadDiagTo (Nat.le_add_left s r) hB.1)
  · exact matrixEquiv_trans
      (matrixEquiv_reindex finSumFinEquiv (matrixEquiv_fromBlocks_diag hA.2 hB.2))
      (matrixEquiv_directSum2_diagonal α β (isCoprime_smith_entries A B α β hA hB hcop))

/-- **Theorem 1** (explicit `r ≤ s` piecewise form, Equation (1) of Newman 1974):
for `r ≤ s`, `S(A ⊕ B) = diag(1, ..., 1, β₁, ..., β_{s-r}, α₁ β_{s-r+1}, ..., α_r β_s)`. -/
theorem theorem1_snf_directSum_le {r s : ℕ} (A : Matrix (Fin r) (Fin r) R)
    (B : Matrix (Fin s) (Fin s) R) (α : Fin r → R) (β : Fin s → R)
    (hrs : r ≤ s) (hA : IsSmithNormalForm A α) (hB : IsSmithNormalForm B β)
    (hcop : IsCoprime A.det B.det) :
    IsSmithNormalForm (directSum2 A B) (smithProdDiag α β) ∧
      (∀ (i : Fin (r + s)), i.val < r → smithProdDiag α β i = 1) ∧
      (∀ (i : Fin (r + s)) (hi₁ : r ≤ i.val) (_hi₂ : i.val < s),
        smithProdDiag α β i = β ⟨i.val - r, by omega⟩) ∧
      (∀ (i : Fin (r + s)) (hi : s ≤ i.val),
        smithProdDiag α β i = α ⟨i.val - s, by omega⟩ * β ⟨i.val - r, by omega⟩) :=
  ⟨theorem1_snf_directSum A B α β hA hB hcop,
    fun i hi => smithProdDiag_apply_lt hrs α β i hi,
    fun i hi₁ hi₂ => smithProdDiag_apply_mid hrs α β i hi₁ hi₂,
    fun i hi => smithProdDiag_apply_ge hrs α β i hi⟩

/-- **Theorem 1** over a PID stated using `IsRelPrime A.det B.det`. -/
theorem theorem1_snf_directSum_pid [IsPrincipalIdealRing R] {r s : ℕ}
    (A : Matrix (Fin r) (Fin r) R) (B : Matrix (Fin s) (Fin s) R)
    (α : Fin r → R) (β : Fin s → R)
    (hA : IsSmithNormalForm A α) (hB : IsSmithNormalForm B β)
    (hrel : IsRelPrime A.det B.det) :
    IsSmithNormalForm (directSum2 A B) (smithProdDiag α β) :=
  theorem1_snf_directSum A B α β hA hB hrel.isCoprime

end Theorem1

section Theorem2

variable {R : Type*} [CommRing R]

/-- Any block unitriangular matrix `[[I, X], [0, I]]` is a unit (unimodular). -/
lemma isUnit_fromBlocks_one_zero_one {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (X : Matrix m n R) :
    IsUnit (Matrix.fromBlocks (1 : Matrix m m R) X 0 (1 : Matrix n n R)) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one,
    one_mul]
  exact isUnit_one

/-- Block multiplication identity (Equations (2)–(3) of Newman 1974):
`[[I, X], [0, I]] * [[A, 0], [0, B]] * [[I, Y], [0, I]] = [[A, A*Y + X*B], [0, B]]`. -/
lemma fromBlocks_unitriangular_mul {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m R) (B : Matrix n n R)
    (X Y : Matrix m n R) :
    Matrix.fromBlocks (1 : Matrix m m R) X 0 (1 : Matrix n n R) *
        Matrix.fromBlocks A 0 0 B *
        Matrix.fromBlocks (1 : Matrix m m R) Y 0 (1 : Matrix n n R) =
      Matrix.fromBlocks A (A * Y + X * B) 0 B := by
  simp [Matrix.fromBlocks_multiply]

/-- Existence of a solution `A * Y + X * B = T` (Equation (3) of Newman 1974) using adjugates
when `(det A, det B) = 1`. -/
lemma exists_sylvester_solution_of_isCoprime {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m R) (B : Matrix n n R)
    (T : Matrix m n R) (hcop : IsCoprime A.det B.det) :
    ∃ X Y : Matrix m n R, A * Y + X * B = T := by
  rcases hcop with ⟨α, β, h⟩
  refine ⟨β • (T * B.adjugate), α • (A.adjugate * T), ?_⟩
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_mul, Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one,
    smul_smul, smul_smul, ← add_smul, h, one_smul]

/-- **Theorem 2** (Newman 1974, unimodular equivalence form): If `(det A, det B) = 1`, then
`[[A, T], [0, B]]` is unimodularly equivalent to `[[A, 0], [0, B]]`. -/
theorem theorem2_equiv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m R) (B : Matrix n n R)
    (T : Matrix m n R) (hcop : IsCoprime A.det B.det) :
    MatrixEquiv (Matrix.fromBlocks A T 0 B) (Matrix.fromBlocks A 0 0 B) := by
  rcases exists_sylvester_solution_of_isCoprime A B T hcop with ⟨X, Y, hXY⟩
  apply matrixEquiv_symm
  refine ⟨Matrix.fromBlocks 1 X 0 1, Matrix.fromBlocks 1 Y 0 1,
    isUnit_fromBlocks_one_zero_one X, isUnit_fromBlocks_one_zero_one Y, ?_⟩
  rw [fromBlocks_unitriangular_mul, hXY]

/-- **Theorem 2** (Newman 1974, Smith normal form statement): If `(det A, det B) = 1`, then
`[[A, T], [0, B]]` and `[[A, 0], [0, B]]` have the exact same Smith normal forms. -/
theorem theorem2_snf {r s : ℕ} (A : Matrix (Fin r) (Fin r) R) (B : Matrix (Fin s) (Fin s) R)
    (T : Matrix (Fin r) (Fin s) R) (hcop : IsCoprime A.det B.det) (d : Fin (r + s) → R) :
    IsSmithNormalForm (fromBlocksFin A T 0 B) d ↔
      IsSmithNormalForm (directSum2 A B) d :=
  isSmithNormalForm_iff_of_matrixEquiv
    (matrixEquiv_reindex finSumFinEquiv (theorem2_equiv A B T hcop)) d

/-- **Remark after Theorem 2** (Newman 1974, p. 5): Combining Theorems 1 and 2, when
`(det A, det B) = 1`, the Smith normal form of `[[A, T], [0, B]]` is completely determined
by the invariant factors of `A` and `B`. -/
theorem theorem2_snf_of_factors {r s : ℕ} (A : Matrix (Fin r) (Fin r) R)
    (B : Matrix (Fin s) (Fin s) R) (T : Matrix (Fin r) (Fin s) R)
    (α : Fin r → R) (β : Fin s → R)
    (hA : IsSmithNormalForm A α) (hB : IsSmithNormalForm B β)
    (hcop : IsCoprime A.det B.det) :
    IsSmithNormalForm (fromBlocksFin A T 0 B) (smithProdDiag α β) :=
  (theorem2_snf A B T hcop (smithProdDiag α β)).2 (theorem1_snf_directSum A B α β hA hB hcop)

/-- **Theorem 2** over a PID stated using `IsRelPrime A.det B.det`. -/
theorem theorem2_snf_pid [IsPrincipalIdealRing R] {r s : ℕ}
    (A : Matrix (Fin r) (Fin r) R) (B : Matrix (Fin s) (Fin s) R)
    (T : Matrix (Fin r) (Fin s) R) (hrel : IsRelPrime A.det B.det) (d : Fin (r + s) → R) :
    IsSmithNormalForm (fromBlocksFin A T 0 B) d ↔
      IsSmithNormalForm (directSum2 A B) d :=
  theorem2_snf A B T hrel.isCoprime d

/-- **Minimal Counterexample** (illustrating Newman 1974, p. 5): Theorem 2 fails without the
coprime determinant hypothesis: over `ℤ`, `[[2, 0], [0, 2]]` has SNF `diag(2, 2)`, whereas
`[[2, 1], [0, 2]]` has SNF `diag(1, 4)`, and the two matrices are not unimodularly equivalent. -/
theorem counterexample_without_coprime :
    IsSmithNormalForm (!![2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ) ![2, 2] ∧
    IsSmithNormalForm (!![2, 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ) ![1, 4] ∧
    ¬ MatrixEquiv (!![2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ) !![2, 1; 0, 2] := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp
  · have h : (!![2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.diagonal ![2, 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [h]
    exact matrixEquiv_refl _
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp
  · refine ⟨!![1, 0; 2, -1], !![0, 1; 1, -2], ?_, ?_, ?_⟩
    · refine ⟨⟨!![1, 0; 2, -1], !![1, 0; 2, -1], ?_, ?_⟩, rfl⟩ <;>
      · ext i j
        fin_cases i <;> fin_cases j <;> decide
    · refine ⟨⟨!![0, 1; 1, -2], !![2, 1; 1, 0], ?_, ?_⟩, rfl⟩ <;>
      · ext i j
        fin_cases i <;> fin_cases j <;> decide
    · ext i j
      fin_cases i <;> fin_cases j <;> decide
  · rintro ⟨U, V, -, -, hUV⟩
    have h2 : (!![2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ)
        = (2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [h2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at hUV
    have h01 := congr_fun (congr_fun hUV 0) 1
    simp at h01
    omega

/-- **Counterexample** (Newman 1974, p. 5, exact matrices): Theorem 2 fails without the
coprime determinant hypothesis: over `ℤ`, `[[4, 0], [0, 6]]` has SNF `diag(2, 12)`, whereas
`[[4, 1], [0, 6]]` has SNF `diag(1, 24)`, and the two matrices are not unimodularly equivalent. -/
theorem counterexample_newman_p5 :
    IsSmithNormalForm (!![4, 0; 0, 6] : Matrix (Fin 2) (Fin 2) ℤ) ![2, 12] ∧
    IsSmithNormalForm (!![4, 1; 0, 6] : Matrix (Fin 2) (Fin 2) ℤ) ![1, 24] ∧
    ¬ MatrixEquiv (!![4, 0; 0, 6] : Matrix (Fin 2) (Fin 2) ℤ) !![4, 1; 0, 6] := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide
  · refine ⟨!![-1, 1; -3, 2], !![1, -3; 1, -2], ?_, ?_, ?_⟩
    · refine ⟨⟨!![-1, 1; -3, 2], !![2, -1; 3, -1], ?_, ?_⟩, rfl⟩ <;>
      · ext i j
        fin_cases i <;> fin_cases j <;> decide
    · refine ⟨⟨!![1, -3; 1, -2], !![-2, 3; -1, 1], ?_, ?_⟩, rfl⟩ <;>
      · ext i j
        fin_cases i <;> fin_cases j <;> decide
    · ext i j
      fin_cases i <;> fin_cases j <;> decide
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide
  · refine ⟨!![1, 0; 6, -1], !![0, 1; 1, -4], ?_, ?_, ?_⟩
    · refine ⟨⟨!![1, 0; 6, -1], !![1, 0; 6, -1], ?_, ?_⟩, rfl⟩ <;>
      · ext i j
        fin_cases i <;> fin_cases j <;> decide
    · refine ⟨⟨!![0, 1; 1, -4], !![4, 1; 1, 0], ?_, ?_⟩, rfl⟩ <;>
      · ext i j
        fin_cases i <;> fin_cases j <;> decide
    · ext i j
      fin_cases i <;> fin_cases j <;> decide
  · rintro ⟨U, V, -, -, hUV⟩
    have hdiv : ∀ a b : Fin 2, (2 : ℤ) ∣ (!![4, 0; 0, 6] : Matrix (Fin 2) (Fin 2) ℤ) a b := by
      intro a b
      fin_cases a <;> fin_cases b <;> decide
    have h01_dvd :
        (2 : ℤ) ∣ (U * (!![4, 0; 0, 6] : Matrix (Fin 2) (Fin 2) ℤ) * V) 0 1 := by
      simp only [Matrix.mul_apply]
      refine Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left ?_ _
      refine Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (hdiv l k) _
    rw [hUV] at h01_dvd
    have h1 : (!![4, 1; 0, 6] : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 1 := rfl
    rw [h1] at h01_dvd
    omega

end Theorem2

section ReplicateDirectSum

variable {R : Type*} [CommRing R]

private lemma matrixEquiv_blockDiagonal' {o : Type*} {n : o → ℕ} [Fintype o] [DecidableEq o]
    {M N : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R} (h : ∀ i, MatrixEquiv (M i) (N i)) :
    MatrixEquiv (Matrix.blockDiagonal' M) (Matrix.blockDiagonal' N) := by
  choose U V hU hV hUV using h
  have hU_inv : ∀ i, ∃ U' : Matrix (Fin (n i)) (Fin (n i)) R,
      U i * U' = 1 ∧ U' * U i = 1 := by
    intro i
    rcases hU i with ⟨u, hu⟩
    exact ⟨↑u⁻¹, by rw [← hu]; exact Units.mul_inv u, by rw [← hu]; exact Units.inv_mul u⟩
  have hV_inv : ∀ i, ∃ V' : Matrix (Fin (n i)) (Fin (n i)) R,
      V i * V' = 1 ∧ V' * V i = 1 := by
    intro i
    rcases hV i with ⟨v, hv⟩
    exact ⟨↑v⁻¹, by rw [← hv]; exact Units.mul_inv v, by rw [← hv]; exact Units.inv_mul v⟩
  choose U' hUU' hU'U using hU_inv
  choose V' hVV' hV'V using hV_inv
  have hbd_one :
      Matrix.blockDiagonal' (fun i : o => (1 : Matrix (Fin (n i)) (Fin (n i)) R)) = 1 := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.blockDiagonal'_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hab : a = b <;> simp [hab]
    · have hne : (⟨i, a⟩ : Σ k, Fin (n k)) ≠ ⟨j, b⟩ := fun heq =>
        hij (congrArg Sigma.fst heq)
      simp [hij, hne]
  refine ⟨Matrix.blockDiagonal' U, Matrix.blockDiagonal' V, ?_, ?_, ?_⟩
  · exact ⟨⟨Matrix.blockDiagonal' U, Matrix.blockDiagonal' U',
      by rw [← Matrix.blockDiagonal'_mul, funext hUU', hbd_one],
      by rw [← Matrix.blockDiagonal'_mul, funext hU'U, hbd_one]⟩, rfl⟩
  · exact ⟨⟨Matrix.blockDiagonal' V, Matrix.blockDiagonal' V',
      by rw [← Matrix.blockDiagonal'_mul, funext hVV', hbd_one],
      by rw [← Matrix.blockDiagonal'_mul, funext hV'V, hbd_one]⟩, rfl⟩
  · rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
    exact congrArg Matrix.blockDiagonal' (funext hUV)

/-- Identification of `Matrix.diagonal (replicateSmithDiag α)` with the block-diagonal
matrix `α₁ I_k ⊕ α₂ I_k ⊕ ⋯ ⊕ α_r I_k` (Newman 1974, p. 5). -/
lemma diagonal_replicateSmithDiag_eq_blockDiagonal {r k : ℕ} (α : Fin r → R) :
    Matrix.diagonal (replicateSmithDiag α) =
      Matrix.reindex
        ((Equiv.prodComm (Fin k) (Fin r)).trans finProdFinEquiv)
        ((Equiv.prodComm (Fin k) (Fin r)).trans finProdFinEquiv)
        (Matrix.blockDiagonal (fun j : Fin r => α j • (1 : Matrix (Fin k) (Fin k) R))) := by
  ext p q
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagonal_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Matrix.diagonal_apply, Equiv.symm_trans_apply, Equiv.prodComm_symm, Equiv.prodComm_apply]
  by_cases hk : k = 0
  · subst hk; exact absurd p.isLt (by omega)
  · by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte, Prod.snd_swap, finProdFinEquiv_symm_apply]
      rfl
    · simp only [hpq, ↓reduceIte]
      split_ifs with h1 h2
      · exfalso
        apply hpq
        apply finProdFinEquiv.symm.injective
        exact Prod.ext (Fin.ext (congrArg Fin.val (by simpa [Prod.swap] using h1)))
          (Fin.ext (congrArg Fin.val (by simpa [Prod.swap] using h2)))
      · rfl
      · rfl

/-- **Passing Remark** (Newman 1974, p. 5): If `S(A) = diag(α₁, …, α_r)`, then the `k`-fold
direct sum `A ⊕ A ⊕ ⋯ ⊕ A` (`k` replicas of `A`) has Smith normal form
`α₁ I_k ⊕ α₂ I_k ⊕ ⋯ ⊕ α_r I_k` (`Matrix.diagonal (replicateSmithDiag α)`). -/
theorem snf_directSum_replicate {r k : ℕ} (A : Matrix (Fin r) (Fin r) R)
    (α : Fin r → R) (hA : IsSmithNormalForm A α) :
    IsSmithNormalForm
      (Matrix.reindex
        (finCongr (by simp [Finset.sum_const, smul_eq_mul, mul_comm] :
          (∑ _ : Fin k, r) = r * k))
        (finCongr (by simp [Finset.sum_const, smul_eq_mul, mul_comm] :
          (∑ _ : Fin k, r) = r * k))
        (reindexToFin (fun _ : Fin k => r) (Matrix.blockDiagonal' (fun _ : Fin k => A))))
      (replicateSmithDiag α) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    exact hA.1 (Fin.mk_le_mk.mpr (Nat.div_le_div_right (Fin.mk_le_mk.mp hij)))
  · let hsum : (∑ _ : Fin k, r) = r * k := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
    let e₁ : (Σ _ : Fin k, Fin r) ≃ Fin (r * k) :=
      (sigmaFinEquiv (fun _ : Fin k => r)).trans (finCongr hsum)
    let e₂ : (Σ _ : Fin k, Fin r) ≃ Fin (r * k) :=
      { toFun := fun p => finProdFinEquiv (p.2, p.1)
        invFun := fun x => ⟨(finProdFinEquiv.symm x).2, (finProdFinEquiv.symm x).1⟩
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun x => finProdFinEquiv.apply_symm_apply x }
    have h_mat_eq :
        Matrix.reindex (finCongr hsum) (finCongr hsum)
            (reindexToFin (fun _ : Fin k => r) (Matrix.blockDiagonal' (fun _ : Fin k => A))) =
          (Matrix.blockDiagonal' (fun _ : Fin k => A)).reindex e₁ e₁ := by
      ext i j
      rfl
    have h_equiv_blocks :
        MatrixEquiv (Matrix.blockDiagonal' (fun _ : Fin k => A))
          (Matrix.blockDiagonal' (fun _ : Fin k => Matrix.diagonal α)) :=
      matrixEquiv_blockDiagonal' (fun _ => hA.2)
    have h_reindexed :
        MatrixEquiv ((Matrix.blockDiagonal' (fun _ : Fin k => A)).reindex e₁ e₁)
          ((Matrix.blockDiagonal' (fun _ : Fin k => Matrix.diagonal α)).reindex e₁ e₁) :=
      matrixEquiv_reindex e₁ h_equiv_blocks
    have h_diag_e₂ :
        (Matrix.blockDiagonal' (fun _ : Fin k => Matrix.diagonal α)).reindex e₂ e₂ =
          Matrix.diagonal (replicateSmithDiag α) := by
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagonal'_apply,
        Matrix.diagonal_apply, replicateSmithDiag, e₂, Equiv.coe_fn_symm_mk]
      by_cases hk : k = 0
      · subst hk; exact absurd i.isLt (by omega)
      · by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, ↓reduceDIte, finProdFinEquiv_symm_apply, cast_eq]
          exact congrArg α (Fin.ext rfl)
        · simp only [hij, ↓reduceIte]
          split_ifs with h1 h2
          · exfalso
            apply hij
            apply finProdFinEquiv.symm.injective
            exact Prod.ext (Fin.ext (congrArg Fin.val h2)) (Fin.ext (congrArg Fin.val h1))
          · rfl
          · rfl
    have h_perm_eq :
        (Matrix.blockDiagonal' (fun _ : Fin k => Matrix.diagonal α)).reindex e₁ e₁ =
          Matrix.diagonal (replicateSmithDiag α ∘ (e₁.symm.trans e₂)) := by
      ext i j
      have hsub := congr_fun (congr_fun h_diag_e₂ (e₂ (e₁.symm i))) (e₂ (e₁.symm j))
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply] at hsub
      simpa only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply,
        Function.comp_apply, Equiv.trans_apply, Equiv.apply_eq_iff_eq] using hsub
    rw [h_mat_eq]
    refine matrixEquiv_trans h_reindexed ?_
    rw [h_perm_eq]
    exact matrixEquiv_symm (matrixEquiv_diagonal_perm (e₁.symm.trans e₂) (replicateSmithDiag α))

end ReplicateDirectSum

section Theorem3

variable {R : Type*} [CommRing R]

/-- Reindexing a block upper-triangular matrix on `Fin (t + 1)` via `sigmaFinSuccEquiv`
splits it into `fromBlocks (diagBlock M 0) T 0 (tailBlock M)`. -/
lemma reindex_sigmaFinSuccEquiv_blockTriangular {t : ℕ} {n : Fin (t + 1) → ℕ}
    (M : Matrix (Σ i : Fin (t + 1), Fin (n i)) (Σ i : Fin (t + 1), Fin (n i)) R)
    (hTri : M.BlockTriangular Sigma.fst) :
    M.reindex (sigmaFinSuccEquiv n) (sigmaFinSuccEquiv n) =
      Matrix.fromBlocks (diagBlock M 0)
        (fun a q => M ⟨0, a⟩ ⟨q.1.succ, q.2⟩)
        0
        (tailBlock M) := by
  ext p q
  rcases p with a | ⟨i, a⟩ <;> rcases q with b | ⟨j, b⟩
  · rfl
  · rfl
  · exact hTri (Fin.succ_pos i)
  · rfl

/-- The trailing `(t × t)` block submatrix of a block upper-triangular matrix is again
block upper-triangular. -/
lemma blockTriangular_tail {t : ℕ} {n : Fin (t + 1) → ℕ}
    (M : Matrix (Σ i : Fin (t + 1), Fin (n i)) (Σ i : Fin (t + 1), Fin (n i)) R)
    (hTri : M.BlockTriangular Sigma.fst) :
    (tailBlock M).BlockTriangular Sigma.fst :=
  fun _ _ hpq => hTri (Fin.succ_lt_succ_iff.2 hpq)

/-- The determinant of a block upper-triangular matrix equals the product of the determinants
of its square diagonal blocks. -/
lemma det_of_blockTriangular_sigma : ∀ {t : ℕ} {n : Fin t → ℕ}
    (M : Matrix (Σ i : Fin t, Fin (n i)) (Σ i : Fin t, Fin (n i)) R),
    M.BlockTriangular Sigma.fst →
    M.det = ∏ i : Fin t, (diagBlock M i).det := by
  intro t
  induction t with
  | zero =>
      intro n M _
      rw [Matrix.det_eq_one_of_card_eq_zero (by simp)]
      simp
  | succ t ih =>
      intro n M hTri
      rw [← Matrix.det_reindex_self (sigmaFinSuccEquiv n) M,
        reindex_sigmaFinSuccEquiv_blockTriangular M hTri]
      have hdet :
          (Matrix.fromBlocks (diagBlock M 0) (fun a q => M ⟨0, a⟩ ⟨q.1.succ, q.2⟩) 0
            (tailBlock M)).det = (diagBlock M 0).det * (tailBlock M).det := by
        convert Matrix.det_fromBlocks_zero₂₁ (diagBlock M 0)
          (fun a q => M ⟨0, a⟩ ⟨q.1.succ, q.2⟩) (tailBlock M)
      rw [hdet, ih (tailBlock M) (blockTriangular_tail M hTri), Fin.prod_univ_succ]
      rfl

/-- **Abstract & Theorem 3** (Newman 1974, unimodular equivalence form): A block
upper-triangular matrix `M` whose square diagonal blocks `M_{ii}` have pairwise coprime
determinants is unimodularly equivalent to the block diagonal matrix `⨁ M_{ii}`. -/
theorem theorem3_equiv : ∀ {t : ℕ} {n : Fin t → ℕ}
    (M : Matrix (Σ i : Fin t, Fin (n i)) (Σ i : Fin t, Fin (n i)) R),
    M.BlockTriangular Sigma.fst →
    Pairwise (fun i j => IsCoprime (diagBlock M i).det (diagBlock M j).det) →
    MatrixEquiv M (Matrix.blockDiagonal' (diagBlock M)) := by
  intro t
  induction t with
  | zero =>
    intro n M _ _
    convert matrixEquiv_refl M
    ext ⟨i, _⟩
    exact Fin.elim0 i
  | succ t ih =>
    intro n M hTri hcop
    rw [← matrixEquiv_reindex_iff (sigmaFinSuccEquiv n)]
    rw [reindex_sigmaFinSuccEquiv_blockTriangular M hTri]
    have hdiag :
        (Matrix.blockDiagonal' (diagBlock M)).reindex (sigmaFinSuccEquiv n) (sigmaFinSuccEquiv n) =
          Matrix.fromBlocks (diagBlock M 0) 0 0
            (Matrix.blockDiagonal' (diagBlock (tailBlock M))) := by
      ext x y
      rcases x with a | ⟨i, a⟩ <;> rcases y with b | ⟨j, b⟩
      · simp [sigmaFinSuccEquiv, Matrix.blockDiagonal']
      · simp [sigmaFinSuccEquiv, Matrix.blockDiagonal', (Fin.succ_ne_zero j).symm]
      · simp [sigmaFinSuccEquiv, Matrix.blockDiagonal', Fin.succ_ne_zero i]
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, sigmaFinSuccEquiv,
          Equiv.coe_fn_symm_mk, Sum.elim_inr, Matrix.fromBlocks_apply₂₂,
          Matrix.blockDiagonal'_apply]
        by_cases hij : i = j
        · subst hij
          simp [diagBlock, tailBlock]
        · have hne : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
          simp [hij, hne]
    rw [hdiag]
    have hTri_tail : (tailBlock M).BlockTriangular Sigma.fst := blockTriangular_tail M hTri
    have hcop0 : IsCoprime (diagBlock M 0).det (tailBlock M).det := by
      rw [det_of_blockTriangular_sigma (tailBlock M) hTri_tail]
      exact IsCoprime.prod_right fun i _ => hcop (Fin.succ_ne_zero i).symm
    have hcop_tail : Pairwise (fun i j => IsCoprime (diagBlock (tailBlock M) i).det
        (diagBlock (tailBlock M) j).det) :=
      fun i j hij => hcop (fun h => hij (Fin.succ_injective _ h))
    exact matrixEquiv_trans
      (theorem2_equiv (diagBlock M 0) (tailBlock M) (fun a q => M ⟨0, a⟩ ⟨q.1.succ, q.2⟩) hcop0)
      (matrixEquiv_fromBlocks_diag (matrixEquiv_refl (diagBlock M 0))
        (ih (tailBlock M) hTri_tail hcop_tail))

/-- **Abstract & Theorem 3** (Newman 1974, SNF equivalence): Under the hypotheses of
Theorem 3, `M` and `M_{11} ⊕ M_{22} ⊕ ⋯ ⊕ M_{tt}` have the exact same Smith normal forms. -/
theorem theorem3_snf_equiv {t : ℕ} {n : Fin t → ℕ}
    (M : Matrix (Σ i : Fin t, Fin (n i)) (Σ i : Fin t, Fin (n i)) R)
    (hTri : M.BlockTriangular Sigma.fst)
    (hcop : Pairwise (fun i j => IsCoprime (diagBlock M i).det (diagBlock M j).det))
    (d : Fin (∑ i : Fin t, n i) → R) :
    IsSmithNormalForm (reindexToFin n M) d ↔
      IsSmithNormalForm (reindexToFin n (Matrix.blockDiagonal' (diagBlock M))) d :=
  isSmithNormalForm_iff_of_matrixEquiv
    (matrixEquiv_reindex (sigmaFinEquiv n) (theorem3_equiv M hTri hcop)) d

/-- Recursive relation between `blockSmithProdDiag` for `t + 1` blocks and `smithProdDiag`
combining block `0` with the trailing `t` blocks. -/
lemma blockSmithProdDiag_succ {t : ℕ} (n : Fin (t + 1) → ℕ)
    (d : ∀ i : Fin (t + 1), Fin (n i) → R) (k : Fin (∑ i : Fin (t + 1), n i)) :
    blockSmithProdDiag n d k =
      smithProdDiag (d 0) (blockSmithProdDiag (n ∘ Fin.succ) (fun i => d i.succ))
        (finCongr (Fin.sum_univ_succ n) k) := by
  have hsum : ∑ i : Fin (t + 1), n i = n 0 + ∑ i : Fin t, n i.succ := Fin.sum_univ_succ n
  simp only [blockSmithProdDiag, smithProdDiag, Fin.prod_univ_succ]
  congr 1
  · simp only [rightPadDiagTo, finCongr_apply, Fin.val_cast, Function.comp_apply]
    by_cases h : n 0 + ∑ i : Fin t, n i.succ - n 0 ≤ k.val
    · have h' : (∑ i : Fin (t + 1), n i) - n 0 ≤ k.val := by omega
      rw [dite_eq_left h', dite_eq_left h]
      congr 1
      apply Fin.ext
      dsimp only
      omega
    · have h' : ¬ (∑ i : Fin (t + 1), n i) - n 0 ≤ k.val := by omega
      rw [dite_eq_right h', dite_eq_right h]
  · simp only [rightPadDiagTo, finCongr_apply, Fin.val_cast, Function.comp_apply]
    by_cases hk : n 0 + ∑ i : Fin t, n i.succ - ∑ i : Fin t, n i.succ ≤ k.val
    · rw [dite_eq_left hk]
      simp only [blockSmithProdDiag, rightPadDiagTo, Function.comp_apply]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi : n i.succ ≤ ∑ j : Fin t, n j.succ :=
        Finset.single_le_sum (f := fun j : Fin t => n j.succ) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      by_cases h : (∑ j : Fin (t + 1), n j) - n i.succ ≤ k.val
      · have h' : (∑ j : Fin t, n j.succ) - n i.succ ≤
            k.val - (n 0 + ∑ j : Fin t, n j.succ - ∑ j : Fin t, n j.succ) := by omega
        rw [dite_eq_left h, dite_eq_left h']
        congr 1
        apply Fin.ext
        dsimp only
        omega
      · have h' : ¬ (∑ j : Fin t, n j.succ) - n i.succ ≤
            k.val - (n 0 + ∑ j : Fin t, n j.succ - ∑ j : Fin t, n j.succ) := by omega
        rw [dite_eq_right h, dite_eq_right h']
    · rw [dite_eq_right hk]
      refine Finset.prod_eq_one fun i _ => ?_
      have hi : n i.succ ≤ ∑ j : Fin t, n j.succ :=
        Finset.single_le_sum (f := fun j : Fin t => n j.succ) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      have h : ¬ (∑ j : Fin (t + 1), n j) - n i.succ ≤ k.val := by omega
      rw [dite_eq_right h]

/-- Matrix product factorization of `Matrix.diagonal (blockSmithProdDiag n d)` as the ordered
matrix product `S(M_{11} ⊕ I) S(I ⊕ M_{22} ⊕ I) ⋯ S(I ⊕ M_{tt})` in Theorem 3. -/
lemma diagonal_blockSmithProdDiag_eq_prod {t : ℕ} (n : Fin t → ℕ)
    (d : ∀ i : Fin t, Fin (n i) → R) :
    Matrix.diagonal (blockSmithProdDiag n d) =
      ((List.finRange t).map fun i =>
        Matrix.diagonal
          (rightPadDiagTo (∑ j : Fin t, n j)
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
            (d i))).prod := by
  let f : Fin t → Fin (∑ j : Fin t, n j) → R := fun i =>
    rightPadDiagTo (∑ j : Fin t, n j)
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      (d i)
  have hlist : ∀ l : List (Fin t),
      (l.map fun i => Matrix.diagonal (f i)).prod =
        Matrix.diagonal (fun k => (l.map fun i => f i k).prod) := by
    intro l
    induction l with
    | nil =>
      simp [Matrix.diagonal_one]
    | cons a l ih =>
      simp [ih, Matrix.diagonal_mul_diagonal]
  rw [hlist (List.finRange t)]
  congr 1

/-- Smith normal form of the block diagonal matrix `⨁ M_{ii}` when the blocks `M_{ii}` have
pairwise coprime determinants and known Smith normal forms `d i`. -/
lemma isSmithNormalForm_blockDiagonal' : ∀ {t : ℕ} {n : Fin t → ℕ}
    (B : ∀ i : Fin t, Matrix (Fin (n i)) (Fin (n i)) R)
    (d : ∀ i : Fin t, Fin (n i) → R),
    Pairwise (fun i j => IsCoprime (B i).det (B j).det) →
    (∀ i, IsSmithNormalForm (B i) (d i)) →
    IsSmithNormalForm (reindexToFin n (Matrix.blockDiagonal' B))
      (blockSmithProdDiag n d) := by
  intro t
  induction t with
  | zero =>
    intro n B d _ _
    have h0 : ∑ i : Fin 0, n i = 0 := by simp
    refine ⟨?_, ?_⟩
    · intro i
      exact absurd i.isLt (by omega)
    · have heq : reindexToFin n (Matrix.blockDiagonal' B) =
          Matrix.diagonal (blockSmithProdDiag n d) := by
        ext i j
        exact absurd i.isLt (by omega)
      rw [heq]
      exact matrixEquiv_refl _
  | succ t ih =>
    intro n B d hcop hsnf
    let n' : Fin t → ℕ := n ∘ Fin.succ
    let B' : ∀ i : Fin t, Matrix (Fin (n' i)) (Fin (n' i)) R := fun i => B i.succ
    let d' : ∀ i : Fin t, Fin (n' i) → R := fun i => d i.succ
    have h_tail : IsSmithNormalForm (reindexToFin n' (Matrix.blockDiagonal' B'))
        (blockSmithProdDiag n' d') :=
      ih B' d' (fun i j hij => hcop ((Fin.succ_injective _).ne hij)) (fun i => hsnf i.succ)
    have hTri : (Matrix.blockDiagonal' B').BlockTriangular Sigma.fst := by
      intro p q hpq
      simp only [Matrix.blockDiagonal'_apply]
      split_ifs with h
      · exact absurd h (ne_of_gt hpq)
      · rfl
    have hdiag : ∀ i : Fin t, diagBlock (Matrix.blockDiagonal' B') i = B' i := by
      intro i
      ext a b
      simp [diagBlock, Matrix.blockDiagonal'_apply]
    have hdet : (reindexToFin n' (Matrix.blockDiagonal' B')).det = ∏ i : Fin t, (B' i).det := by
      rw [reindexToFin, Matrix.det_reindex_self, det_of_blockTriangular_sigma _ hTri]
      exact Finset.prod_congr rfl fun i _ => by rw [hdiag i]
    have hcop0 : IsCoprime (B 0).det (reindexToFin n' (Matrix.blockDiagonal' B')).det := by
      rw [hdet]
      exact IsCoprime.prod_right fun i _ => hcop (Fin.succ_ne_zero i).symm
    have h1 : IsSmithNormalForm
        (directSum2 (B 0) (reindexToFin n' (Matrix.blockDiagonal' B')))
        (smithProdDiag (d 0) (blockSmithProdDiag n' d')) :=
      theorem1_snf_directSum (B 0) (reindexToFin n' (Matrix.blockDiagonal' B'))
        (d 0) (blockSmithProdDiag n' d') (hsnf 0) h_tail hcop0
    let e_sum : Fin (n 0 + ∑ i : Fin t, n' i) ≃ Fin (∑ i : Fin (t + 1), n i) :=
      finCongr (Fin.sum_univ_succ n).symm
    have h_reindex_eq :
        reindexToFin n (Matrix.blockDiagonal' B) =
          (directSum2 (B 0) (reindexToFin n' (Matrix.blockDiagonal' B'))).reindex e_sum e_sum := by
      have h_step1 :
          (Matrix.blockDiagonal' B).reindex (sigmaFinSuccEquiv n) (sigmaFinSuccEquiv n) =
            Matrix.fromBlocks (B 0) 0 0 (Matrix.blockDiagonal' B') := by
        ext p q
        rcases p with a | ⟨i, a⟩ <;> rcases q with b | ⟨j, b⟩
        · simp [sigmaFinSuccEquiv, Matrix.blockDiagonal'_apply]
        · simp [sigmaFinSuccEquiv, Matrix.blockDiagonal'_apply, (Fin.succ_ne_zero j).symm]
        · simp [sigmaFinSuccEquiv, Matrix.blockDiagonal'_apply, Fin.succ_ne_zero i]
        · simp [sigmaFinSuccEquiv, Matrix.blockDiagonal'_apply, B']
      have h_step2 :
          (Matrix.fromBlocks (B 0) 0 0 (Matrix.blockDiagonal' B')).reindex
              (Equiv.sumCongr (Equiv.refl _) (sigmaFinEquiv n'))
              (Equiv.sumCongr (Equiv.refl _) (sigmaFinEquiv n')) =
            Matrix.fromBlocks (B 0) 0 0 (reindexToFin n' (Matrix.blockDiagonal' B')) := by
        ext p q
        rcases p with a | a <;> rcases q with b | b <;> simp [reindexToFin]
      ext i j
      have h1' := congr_fun (congr_fun h_step2
        (finSumFinEquiv.symm (e_sum.symm i))) (finSumFinEquiv.symm (e_sum.symm j))
      have h2' := congr_fun (congr_fun h_step1
        ((Equiv.sumCongr (Equiv.refl _) (sigmaFinEquiv n')).symm
          (finSumFinEquiv.symm (e_sum.symm i))))
        ((Equiv.sumCongr (Equiv.refl _) (sigmaFinEquiv n')).symm
          (finSumFinEquiv.symm (e_sum.symm j)))
      simpa only [reindexToFin, directSum2, fromBlocksFin, sigmaFinEquiv, e_sum,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_trans_apply] using h2'.trans h1'
    refine ⟨?_, ?_⟩
    · intro i j hij
      rw [blockSmithProdDiag_succ n d i, blockSmithProdDiag_succ n d j]
      exact h1.1 (show finCongr (Fin.sum_univ_succ n) i ≤ finCongr (Fin.sum_univ_succ n) j from hij)
    · rw [h_reindex_eq]
      have h_diag_eq :
          (Matrix.diagonal (smithProdDiag (d 0) (blockSmithProdDiag n' d'))).reindex e_sum e_sum =
            Matrix.diagonal (blockSmithProdDiag n d) := by
        ext i j
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply,
          Equiv.apply_eq_iff_eq]
        split_ifs with h
        · exact (blockSmithProdDiag_succ n d i).symm
        · rfl
      rw [← h_diag_eq]
      exact matrixEquiv_reindex e_sum h1.2

/-- **Theorem 3** (Newman 1974, full SNF product formula): If `M` is block upper-triangular
with square diagonal blocks `M_{ii}` having pairwise coprime determinants and Smith normal
forms `d i`, then the Smith normal form of `M` is `blockSmithProdDiag n d`, i.e.,
`S(M) = S(M_{11} ⊕ I) S(I ⊕ M_{22} ⊕ I) ⋯ S(I ⊕ M_{tt})`. -/
theorem theorem3_snf_prod {t : ℕ} {n : Fin t → ℕ}
    (M : Matrix (Σ i : Fin t, Fin (n i)) (Σ i : Fin t, Fin (n i)) R)
    (d : ∀ i : Fin t, Fin (n i) → R)
    (hTri : M.BlockTriangular Sigma.fst)
    (hcop : Pairwise (fun i j => IsCoprime (diagBlock M i).det (diagBlock M j).det))
    (hd : ∀ i, IsSmithNormalForm (diagBlock M i) (d i)) :
    IsSmithNormalForm (reindexToFin n M) (blockSmithProdDiag n d) :=
  (theorem3_snf_equiv M hTri hcop (blockSmithProdDiag n d)).2
    (isSmithNormalForm_blockDiagonal' (diagBlock M) d hcop hd)

/-- **Theorem 3** over a PID stated using `IsRelPrime` on the diagonal block determinants. -/
theorem theorem3_snf_pid [IsPrincipalIdealRing R] {t : ℕ} {n : Fin t → ℕ}
    (M : Matrix (Σ i : Fin t, Fin (n i)) (Σ i : Fin t, Fin (n i)) R)
    (d : ∀ i : Fin t, Fin (n i) → R)
    (hTri : M.BlockTriangular Sigma.fst)
    (hrel : Pairwise (fun i j => IsRelPrime (diagBlock M i).det (diagBlock M j).det))
    (hd : ∀ i, IsSmithNormalForm (diagBlock M i) (d i)) :
    IsSmithNormalForm (reindexToFin n M) (blockSmithProdDiag n d) :=
  theorem3_snf_prod M d hTri (fun _ _ hne => (hrel hne).isCoprime) hd

end Theorem3

section NonVacuity

/-- Concrete non-vacuity witness over `ℤ` showing that the hypotheses of Theorems 1, 2, and 3
are nontrivially satisfiable: `A = diag(2, 4)` (`det = 8`), `B = diag(3, 9)` (`det = 27`),
and `T = !![1, 2; 3, 4]` satisfy `IsCoprime A.det B.det` and yield
`IsSmithNormalForm (fromBlocksFin A T 0 B) ![1, 1, 6, 36]`. -/
theorem nonvacuity_witness :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.diagonal ![2, 4]
    let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.diagonal ![3, 9]
    let T : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 3, 4]
    IsSmithNormalForm (fromBlocksFin A T 0 B) ![1, 1, 6, 36] := by
  dsimp only
  have hdiag : smithProdDiag (![2, 4] : Fin 2 → ℤ) (![3, 9] : Fin 2 → ℤ) = ![1, 1, 6, 36] := by
    ext i
    fin_cases i <;> decide
  rw [← hdiag]
  refine theorem2_snf_of_factors _ _ _ ![2, 4] ![3, 9] ?_ ?_ ?_
  · refine ⟨fun i j hij => ?_, matrixEquiv_refl _⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide
  · refine ⟨fun i j hij => ?_, matrixEquiv_refl _⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, det_diagonal, Fin.prod_univ_two, Fin.isValue,
    cons_val_zero, cons_val_one, cons_val_fin_one, Int.reduceMul]
  exact ⟨-10, 3, by norm_num⟩

/-- Concrete `3`-block upper-triangular non-vacuity witness over `ℤ` exercising Theorem 3
(`theorem3_snf_prod`) with block sizes `(1, 1, 2)`, diagonal blocks `[2]`, `[3]`, `diag(5, 25)`
(determinants `2, 3, 125`), and nonzero upper-triangular off-diagonal blocks, yielding SNF
`diag(1, 1, 5, 150)`. -/
theorem nonvacuity_witness_three_blocks :
    let n : Fin 3 → ℕ
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => 1
      | ⟨2, _⟩ => 2
    let M : Matrix (Σ i : Fin 3, Fin (n i)) (Σ i : Fin 3, Fin (n i)) ℤ :=
      fun p q =>
        if p.1 = q.1 then
          if p.1 = 0 then 2
          else if p.1 = 1 then 3
          else if p.2.val = 0 ∧ q.2.val = 0 then 5
          else if p.2.val = 1 ∧ q.2.val = 1 then 25
          else 0
        else if p.1 < q.1 then 1 else 0
    IsSmithNormalForm (reindexToFin n M) ![1, 1, 5, 150] := by
  intro n M
  let d : ∀ i : Fin 3, Fin (n i) → ℤ
    | ⟨0, _⟩ => ![2]
    | ⟨1, _⟩ => ![3]
    | ⟨2, _⟩ => ![5, 25]
  have hTri : M.BlockTriangular Sigma.fst := by
    intro p q hpq
    simp [M, ne_of_gt hpq, not_lt.mpr (le_of_lt hpq)]
  have hcop : Pairwise (fun i j => IsCoprime (diagBlock M i).det (diagBlock M j).det) := by
    have hdet0 : (diagBlock M ⟨0, by decide⟩).det = 2 := by
      rw [Matrix.det_fin_one]; rfl
    have hdet1 : (diagBlock M ⟨1, by decide⟩).det = 3 := by
      rw [Matrix.det_fin_one]; rfl
    have hdet2 : (diagBlock M ⟨2, by decide⟩).det = 125 := by
      rw [Matrix.det_fin_two]; rfl
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢ <;>
      first
      | exact absurd rfl hij
      | (rw [hdet0, hdet1]; exact ⟨-1, 1, by decide⟩)
      | (rw [hdet0, hdet2]; exact ⟨-62, 1, by decide⟩)
      | (rw [hdet1, hdet0]; exact ⟨1, -1, by decide⟩)
      | (rw [hdet1, hdet2]; exact ⟨42, -1, by decide⟩)
      | (rw [hdet2, hdet0]; exact ⟨1, -62, by decide⟩)
      | (rw [hdet2, hdet1]; exact ⟨-1, 42, by decide⟩)
  have hd : ∀ i, IsSmithNormalForm (diagBlock M i) (d i) := by
    intro i
    fin_cases i <;> dsimp only
    · refine ⟨fun a b _ => by fin_cases a; fin_cases b; exact dvd_refl _, ?_⟩
      have heq : diagBlock M ⟨0, by decide⟩ = Matrix.diagonal (d ⟨0, by decide⟩) := by
        ext a b; fin_cases a; fin_cases b; rfl
      exact heq ▸ matrixEquiv_refl _
    · refine ⟨fun a b _ => by fin_cases a; fin_cases b; exact dvd_refl _, ?_⟩
      have heq : diagBlock M ⟨1, by decide⟩ = Matrix.diagonal (d ⟨1, by decide⟩) := by
        ext a b; fin_cases a; fin_cases b; rfl
      exact heq ▸ matrixEquiv_refl _
    · refine ⟨fun a b hab => ?_, ?_⟩
      · fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide
      · have heq : diagBlock M ⟨2, by decide⟩ = Matrix.diagonal (d ⟨2, by decide⟩) := by
          ext a b; fin_cases a <;> fin_cases b <;> rfl
        exact heq ▸ matrixEquiv_refl _
  have hdiag : blockSmithProdDiag n d =
      (![1, 1, 5, 150] : Fin (∑ i : Fin 3, n i) → ℤ) := by
    ext k
    fin_cases k <;> decide
  have hres := theorem3_snf_prod M d hTri hcop hd
  rw [hdiag] at hres
  exact hres

end NonVacuity

end Papers.newman_smith_normal_form_1974
