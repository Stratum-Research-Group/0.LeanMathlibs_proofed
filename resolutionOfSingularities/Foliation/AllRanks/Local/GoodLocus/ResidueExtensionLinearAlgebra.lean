import Mathlib

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing

theorem exists_decomposition_linearIndependent_over_extension {κ κ' : Type*} [Field κ] [Field κ'] [Algebra κ κ'] {n : ℕ} (c : Fin n → κ') :
    ∃ (p : ℕ) (C : Fin p → κ') (Λ : Fin p → Fin n → κ),
      (∀ i, c i = ∑ α, algebraMap κ κ' (Λ α i) * C α) ∧
      ∀ μ : Fin p → κ, ∑ α, algebraMap κ κ' (μ α) * C α = 0 → μ = 0 := by
  classical
  have : Module.Finite κ (Submodule.span κ (Set.range c)) :=
    FiniteDimensional.span_of_finite κ (Set.finite_range c)
  obtain ⟨C, -, hspan, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq κ (Set.range c)
  have hmem : ∀ i, ∃ d : Fin _ → κ, ∑ α, d α • C α = c i := fun i => by
    refine (Submodule.mem_span_range_iff_exists_fun κ).1 ?_
    rw [hspan]; exact Submodule.subset_span ⟨i, rfl⟩
  choose d hd using hmem
  refine ⟨_, C, fun α i => d i α, fun i => ?_, fun μ hμ => ?_⟩
  · rw [← hd i]; simp only [Algebra.smul_def]
  · have := Fintype.linearIndependent_iff.1 hli μ (by simpa only [Algebra.smul_def] using hμ)
    exact funext this

theorem exists_basis_modulo_of_fg {O M : Type*} [CommRing O] [IsLocalRing O] [AddCommGroup M] [Module O M]
    (P N Q : Submodule O M) (hNP : N ≤ P) (hmQ : maximalIdeal O • P ≤ Q) (hP : P.FG) :
    ∃ (s : ℕ) (x : Fin s → M), (∀ j, x j ∈ N) ∧ (∀ y ∈ N, ∃ b : Fin s → O, y - ∑ j, b j • x j ∈ Q) ∧
      ∀ b : Fin s → O, ∑ j, b j • x j ∈ Q → ∀ j, b j ∈ maximalIdeal O := by
  classical
  set Q' : Submodule O P := Q.comap P.subtype with hQ'
  have hQm : ∀ z : P, z ∈ Q' ↔ (z : M) ∈ Q := fun z => Iff.rfl
  have htor : Module.IsTorsionBySet O (P ⧸ Q') (maximalIdeal O : Set O) := by
    intro z r
    induction z using Submodule.Quotient.induction_on with
    | H z =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hQm]
      exact hmQ (Submodule.smul_mem_smul r.2 z.2)
  let _ : Module (ResidueField O) (P ⧸ Q') := htor.module
  have : IsScalarTower O (ResidueField O) (P ⧸ Q') := htor.isScalarTower
  have : Module.Finite O P := Module.Finite.iff_fg.mpr hP
  have : Module.Finite (ResidueField O) (P ⧸ Q') := Module.Finite.of_restrictScalars_finite O _ _
  let S : Set (P ⧸ Q') := {v | ∃ y : P, (y : M) ∈ N ∧ Q'.mkQ y = v}
  obtain ⟨f, hfS, hspan, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq (ResidueField O) S
  choose yv hyN hyf using hfS
  have hsm : ∀ (b : O) (v : P ⧸ Q'), residue O b • v = b • v := fun b v => by
    rw [← ResidueField.algebraMap_eq, algebraMap_smul]
  refine ⟨_, fun j => (yv j : M), hyN, fun y hy => ?_, fun b hb j => ?_⟩
  · have hyP := hNP hy
    have hin : Q'.mkQ ⟨y, hyP⟩ ∈ Submodule.span (ResidueField O) (Set.range f) := by
      rw [hspan]; exact Submodule.subset_span ⟨⟨y, hyP⟩, hy, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hin
    choose c' hc' using fun j => residue_surjective (R := O) (c j)
    refine ⟨c', ?_⟩
    have h0 : Q'.mkQ (⟨y, hyP⟩ - ∑ j, c' j • yv j) = 0 := by
      rw [map_sub, map_sum, sub_eq_zero, ← hc]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [LinearMap.map_smul, hyf j, ← hc' j, hsm]
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hQm] at h0
    simpa using h0
  · have hbP : ∑ j, b j • yv j ∈ Q' := by
      rw [hQm]; simpa using hb
    have h0 : ∑ j, residue O (b j) • f j = 0 := by
      have := (Submodule.Quotient.mk_eq_zero Q').2 hbP
      rw [← this, ← Submodule.mkQ_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsm, LinearMap.map_smul, hyf j]
    have := Fintype.linearIndependent_iff.1 hli _ h0 j
    exact (residue_eq_zero_iff _).1 this

theorem fromBlocks_zero_right_pow {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m m R) (B : Matrix n m R) (k : ℕ) :
    Matrix.fromBlocks A (0 : Matrix m n R) B (0 : Matrix n n R) ^ (k + 1) =
      Matrix.fromBlocks (A ^ (k + 1)) (0 : Matrix m n R) (B * A ^ k) (0 : Matrix n n R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Matrix.fromBlocks_multiply]
    simp [pow_succ, Matrix.mul_assoc]

theorem isNilpotent_fromBlocks_zero_right_iff {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m m R) (B : Matrix n m R) :
    IsNilpotent (Matrix.fromBlocks A (0 : Matrix m n R) B (0 : Matrix n n R)) ↔ IsNilpotent A := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    have h1 : Matrix.fromBlocks A (0 : Matrix m n R) B (0 : Matrix n n R) ^ (k + 1) = 0 := by
      rw [pow_succ, hk, zero_mul]
    rw [fromBlocks_zero_right_pow] at h1
    rw [← Matrix.fromBlocks_zero, Matrix.fromBlocks_inj] at h1
    exact h1.1
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    rw [fromBlocks_zero_right_pow, pow_succ, hk]
    simp

end Foliation.AllRanks.Local.GoodLocus
