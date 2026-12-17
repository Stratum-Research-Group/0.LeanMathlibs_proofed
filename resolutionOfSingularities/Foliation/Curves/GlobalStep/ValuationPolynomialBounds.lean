import Mathlib

namespace Foliation.Curves.GlobalStep
open MvPolynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

def nonnegValuationSubalgebra (μ : AddValuation K (WithTop ℤ)) (htriv : ∀ c : k, c ≠ 0 → μ (algebraMap k K c) = 0) :
    Subalgebra k K where
  carrier := {x | 0 ≤ μ x}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, AddValuation.map_mul] at *; exact add_nonneg ha hb
  add_mem' {a b} ha hb := le_trans (le_min ha hb) (AddValuation.map_add μ a b)
  algebraMap_mem' c := by
    by_cases hc : c = 0
    · simp [hc]
    · show 0 ≤ μ _; rw [htriv c hc]

theorem val_aeval_nonneg_of_nonneg {σ : Type*} (μ : AddValuation K (WithTop ℤ))
    (htriv : ∀ c : k, c ≠ 0 → μ (algebraMap k K c) = 0) (z : σ → K) (hz : ∀ i, 0 ≤ μ (z i))
    (P : MvPolynomial σ k) : 0 ≤ μ (aeval z P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C]
    by_cases ha : a = 0
    · simp [ha]
    · rw [htriv a ha]
  | add p q hp hq => rw [map_add]; exact le_trans (le_min hp hq) (μ.map_add _ _)
  | mul_X p i hp => rw [map_mul, aeval_X, μ.map_mul]; exact add_nonneg hp (hz i)

theorem aeval_finCons_eq_eval₂_finSuccEquiv {n : ℕ} (s : K) (y : Fin n → K) (P : MvPolynomial (Fin (n + 1)) k) :
    aeval (Fin.cons s y : Fin (n + 1) → K) P =
      Polynomial.eval₂ (aeval y).toRingHom s (MvPolynomial.finSuccEquiv k n P) := by
  have : (aeval (Fin.cons s y : Fin (n + 1) → K)).toRingHom =
      (Polynomial.eval₂RingHom (aeval y).toRingHom s).comp
        (MvPolynomial.finSuccEquiv k n).toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ ?_ i
      · simp [finSuccEquiv_X_zero]
      · intro j; simp [finSuccEquiv_X_succ]
  exact congrArg (fun f => f P) this

section Setup

variable (μ : AddValuation K (WithTop ℤ)) (htriv : ∀ c : k, c ≠ 0 → μ (algebraMap k K c) = 0)
  {n : ℕ} (s : K) (hs : μ s = 1) (y : Fin n → K)
  (hy : ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → μ (MvPolynomial.aeval y P) = 0)

include hy in
theorem val_eq_zero_of_residually_independent (j : Fin n) : μ (y j) = 0 := by
  simpa using hy (X j) (X_ne_zero j)

include htriv hs hy in
theorem val_aeval_finCons_nonneg (P : MvPolynomial (Fin (n + 1)) k) :
    0 ≤ μ (aeval (Fin.cons s y : Fin (n + 1) → K) P) := by
  refine val_aeval_nonneg_of_nonneg μ htriv _ (fun i => ?_) P
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [hs]
  · simp [val_eq_zero_of_residually_independent μ y hy j]

include htriv hs hy in
theorem val_eval₂_aeval_nonneg (R : Polynomial (MvPolynomial (Fin n) k)) :
    0 ≤ μ (Polynomial.eval₂ (aeval y).toRingHom s R) := by
  have := val_aeval_finCons_nonneg μ htriv s hs y hy ((MvPolynomial.finSuccEquiv k n).symm R)
  rwa [aeval_finCons_eq_eval₂_finSuccEquiv, AlgEquiv.apply_symm_apply] at this

include htriv hs hy in

theorem aeval_finCons_eq_pow_mul_unitValue (P : MvPolynomial (Fin (n + 1)) k) (hP : P ≠ 0) :
    ∃ m : ℕ, ∃ P' : MvPolynomial (Fin (n + 1)) k,
      aeval (Fin.cons s y : Fin (n + 1) → K) P = s ^ m * aeval (Fin.cons s y : Fin (n + 1) → K) P' ∧
      μ (aeval (Fin.cons s y : Fin (n + 1) → K) P') = 0 := by
  set Q := MvPolynomial.finSuccEquiv k n P with hQdef
  have hQ : Q ≠ 0 := by
    intro h; apply hP; apply (MvPolynomial.finSuccEquiv k n).injective; rw [← hQdef, h, map_zero]
  obtain ⟨Q', hQ'⟩ : Polynomial.X ^ Q.natTrailingDegree ∣ Q :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  refine ⟨Q.natTrailingDegree, (MvPolynomial.finSuccEquiv k n).symm Q', ?_, ?_⟩
  · rw [aeval_finCons_eq_eval₂_finSuccEquiv, aeval_finCons_eq_eval₂_finSuccEquiv, AlgEquiv.apply_symm_apply, ← hQdef]
    conv_lhs => rw [hQ']
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  · rw [aeval_finCons_eq_eval₂_finSuccEquiv, AlgEquiv.apply_symm_apply]
    have hc : Q'.coeff 0 ≠ 0 := by
      have h1 : Q.coeff Q.natTrailingDegree = Q'.coeff 0 := by
        have := congrArg (fun R => R.coeff Q.natTrailingDegree) hQ'
        rw [show Q.coeff Q.natTrailingDegree = (Polynomial.X ^ Q.natTrailingDegree * Q').coeff Q.natTrailingDegree from this, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
      rw [← h1]
      exact mt Polynomial.trailingCoeff_eq_zero.mp hQ
    rw [← Q'.divX_mul_X_add, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
      Polynomial.eval₂_C, add_comm, μ.map_add_eq_of_lt_left]
    · exact hy _ hc
    · rw [show (aeval y).toRingHom (Q'.coeff 0) = aeval y (Q'.coeff 0) from rfl, hy _ hc, μ.map_mul, hs]
      exact lt_of_lt_of_le (by norm_num) (le_add_of_nonneg_left (val_eval₂_aeval_nonneg μ htriv s hs y hy _))

include htriv hs hy in
theorem val_aeval_finCons_eq_natCast (P : MvPolynomial (Fin (n + 1)) k) (hP : P ≠ 0) :
    ∃ m : ℕ, μ (aeval (Fin.cons s y : Fin (n + 1) → K) P) = (m : WithTop ℤ) := by
  obtain ⟨m, P', h1, h2⟩ := aeval_finCons_eq_pow_mul_unitValue μ htriv s hs y hy P hP
  refine ⟨m, ?_⟩
  rw [h1, μ.map_mul, μ.map_pow, hs, h2, add_zero]
  simp

include htriv hs hy in
theorem algebraicIndependent_finCons_of_residually_independent : AlgebraicIndependent k (Fin.cons s y : Fin (n + 1) → K) := by
  rw [AlgebraicIndependent, injective_iff_map_eq_zero]
  intro P hP
  by_contra hne
  obtain ⟨m, hm⟩ := val_aeval_finCons_eq_natCast μ htriv s hs y hy P hne
  rw [hP, AddValuation.map_zero] at hm
  exact WithTop.top_ne_coe hm

end Setup

end Foliation.Curves.GlobalStep
