import Mathlib
import Foliation.AllRanks.Local.GoodLocus.CotangentActionStatements

universe u v

namespace Foliation.AllRanks.Local.GoodLocus

open MvPolynomial

theorem matrix_pow_card_eq_zero_of_isNilpotent {F : Type*} [Field F] {c : ℕ} {N : Matrix (Fin c) (Fin c) F}
    (h : IsNilpotent N) : N ^ c = 0 := by
  have h1 := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h
  have h2 : N.charpoly = Polynomial.X ^ Fintype.card (Fin c) := sub_eq_zero.mp h1.eq_zero
  have h3 := Matrix.aeval_self_charpoly N
  rw [h2] at h3
  simpa using h3

variable {K : Type u} [Field K]

noncomputable def genericMatrixCombination (s c : ℕ) (A : Fin s → Matrix (Fin c) (Fin c) K) :
    Matrix (Fin c) (Fin c) (MvPolynomial (Fin s) K) :=
  ∑ j, (X j : MvPolynomial (Fin s) K) • (A j).map C

noncomputable def nilpotentMemberIdeal (s c : ℕ) (A : Fin s → Matrix (Fin c) (Fin c) K) (i : Fin s) :
    Ideal (MvPolynomial (Fin s) K) :=
  Ideal.span ({p | ∃ a b, p = (genericMatrixCombination s c A ^ c) a b} ∪ {X i - 1})

theorem genericMatrixCombination_map {L : Type v} [Field L] [Algebra K L] (s c : ℕ) (A : Fin s → Matrix (Fin c) (Fin c) K)
    (w : Fin s → L) :
    (genericMatrixCombination s c A).map (aeval w) = ∑ j, w j • (A j).map (algebraMap K L) := by
  ext a b
  simp [genericMatrixCombination, Matrix.sum_apply, Matrix.map_apply, Matrix.smul_apply, map_sum, aeval_X, aeval_C]

theorem genericMatrixCombination_pow_map {L : Type v} [Field L] [Algebra K L] (s c : ℕ) (A : Fin s → Matrix (Fin c) (Fin c) K)
    (w : Fin s → L) :
    (genericMatrixCombination s c A ^ c).map (aeval w) = (∑ j, w j • (A j).map (algebraMap K L)) ^ c := by
  have h := map_pow ((aeval w).toRingHom.mapMatrix :
      Matrix (Fin c) (Fin c) (MvPolynomial (Fin s) K) →+* Matrix (Fin c) (Fin c) L) (genericMatrixCombination s c A) c
  simp only [RingHom.mapMatrix_apply] at h
  have h' : (genericMatrixCombination s c A ^ c).map (aeval w) = (genericMatrixCombination s c A).map (aeval w) ^ c := h
  rw [h', genericMatrixCombination_map]

theorem exists_nonzero_nilpotent_combination_iff (L : Type v) [Field L] [Algebra K L] [IsAlgClosed L] (s c : ℕ)
    (A : Fin s → Matrix (Fin c) (Fin c) K) :
    (∃ v : Fin s → L, v ≠ 0 ∧ IsNilpotent (∑ j, v j • (A j).map (algebraMap K L))) ↔
      ∃ i, nilpotentMemberIdeal s c A i ≠ ⊤ := by
  constructor
  · rintro ⟨v, hv, hN⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have hi' : v i ≠ 0 := hi
    let w : Fin s → L := (v i)⁻¹ • v
    have hw : (∑ j, w j • (A j).map (algebraMap K L)) = (v i)⁻¹ • ∑ j, v j • (A j).map (algebraMap K L) := by
      simp only [w, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
    have hNw : IsNilpotent (∑ j, w j • (A j).map (algebraMap K L)) := by
      rw [hw]; exact hN.smul _
    have hpow := matrix_pow_card_eq_zero_of_isNilpotent hNw
    have hzero : ∀ p ∈ nilpotentMemberIdeal s c A i, aeval w p = 0 := by
      intro p hp
      refine Submodule.span_induction (p := fun p _ => aeval w p = 0) ?_ ?_ ?_ ?_ hp
      · rintro q (⟨a, b, rfl⟩ | hq)
        · have := congrArg (fun M => M a b) (genericMatrixCombination_pow_map s c A w)
          simp only [Matrix.map_apply] at this
          rw [this, hpow]; rfl
        · rw [Set.mem_singleton_iff] at hq
          subst hq
          simp [w, inv_mul_cancel₀ hi']
      · simp
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro r x _ hx; simp [hx]
    refine ⟨i, fun htop => ?_⟩
    have := hzero 1 (by rw [htop]; trivial)
    simp at this
  · rintro ⟨i, hI⟩
    have hne : (zeroLocus L (nilpotentMemberIdeal s c A i)).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have h1 := vanishingIdeal_zeroLocus_eq_radical (K := L) (nilpotentMemberIdeal s c A i)
      rw [h, vanishingIdeal_empty] at h1
      exact hI (Ideal.radical_eq_top.mp h1.symm)
    obtain ⟨w, hw⟩ := hne
    rw [mem_zeroLocus_iff] at hw
    have hwi : w i = 1 := by
      have := hw (X i - 1) (Ideal.subset_span (Or.inr rfl))
      simpa [sub_eq_zero] using this
    refine ⟨w, fun h0 => ?_, c, ?_⟩
    · have := congrFun h0 i
      rw [hwi] at this
      exact one_ne_zero this
    · rw [← genericMatrixCombination_pow_map]
      ext a b
      simp only [Matrix.map_apply, Matrix.zero_apply]
      exact hw _ (Ideal.subset_span (Or.inl ⟨a, b, rfl⟩))

theorem exists_nonzero_nilpotent_combination_isAlgClosed_iff (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] [IsAlgClosed L] (s c : ℕ)
    (A : Fin s → Matrix (Fin c) (Fin c) K) :
    (∃ v : Fin s → AlgebraicClosure K, v ≠ 0 ∧
        IsNilpotent (∑ j, v j • (A j).map (algebraMap K (AlgebraicClosure K)))) ↔
      (∃ v : Fin s → L, v ≠ 0 ∧ IsNilpotent (∑ j, v j • (A j).map (algebraMap K L))) :=
  (exists_nonzero_nilpotent_combination_iff (AlgebraicClosure K) s c A).trans (exists_nonzero_nilpotent_combination_iff L s c A).symm

theorem nonzeroNilpotentCombination_independent_of_isAlgClosed : NilpotentPencilIndependentOfAlgClosedField.{u,v} := fun K L _ _ _ _ s c A => exists_nonzero_nilpotent_combination_isAlgClosed_iff K L s c A

end Foliation.AllRanks.Local.GoodLocus
