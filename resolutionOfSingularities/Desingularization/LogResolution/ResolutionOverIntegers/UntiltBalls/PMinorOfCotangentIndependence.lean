import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CotangentIndependenceOfPMinor
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DerivationPartialDerivatives

open MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime] {N c : ℕ} {z : Ideal (IntMvPolynomial N)} [z.IsPrime]

theorem det_map_pow_eq_pow_det (hpz : (p : IntMvPolynomial N) ∈ z) {m : ℕ} (A : Matrix (Fin m) (Fin m) (IntMvPolynomial N ⧸ z)) :
    (A.map (· ^ p)).det = A.det ^ p := by
  have : CharP (IntMvPolynomial N ⧸ z) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (natCast_quotient_eq_zero hpz)
  have h := RingHom.map_det (frobenius (IntMvPolynomial N ⧸ z) p) A
  have e : A.map (frobenius (IntMvPolynomial N ⧸ z) p) = A.map (· ^ p) := by
    ext i j
    simp [frobenius_def]
  rw [RingHom.mapMatrix_apply, e, frobenius_def] at h
  exact h.symm

theorem pMinorOut_of_indepAt (hpz : (p : IntMvPolynomial N) ∈ z) {F G : Fin c → IntMvPolynomial N} (hF : ∀ j, F j ∈ z)
    (hG : ∀ j, (p : IntMvPolynomial N) * G j = expand p (F j) - F j ^ p) (hind : IsCotangentLinearIndependent F z) : HasPDerivationMinorNotMem p F G z := by
  classical
  rw [pMinorOut_iff_exists_det_submatrix_ne_zero F G hG]
  by_cases hA : ∃ s : Fin c ↪ Fin N, ((jacobianMod z F).submatrix id s).det ≠ 0
  · obtain ⟨s, hs⟩ := hA
    refine ⟨s.trans (Fin.succEmb N), ?_⟩
    have : (pDerivationMatrix p z F).submatrix id (s.trans (Fin.succEmb N)) =
        ((jacobianMod z F).submatrix id s).map (· ^ p) := by
      ext j k
      simp [pDerivationMatrix, jacobianMod, pDerivationRow]
    rw [this, det_map_pow_eq_pow_det hpz]
    exact pow_ne_zero _ hs
  push Not at hA
  obtain ⟨v, hv0, hv⟩ := exists_ne_zero_vecMul_eq_zero_of_det_submatrix_eq_zero _ hA
  obtain ⟨j0, hj0⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 (funext h)
  cases c with
  | zero => exact j0.elim0
  | succ c' =>
  choose l hl using fun j => Ideal.Quotient.mk_surjective (v j)
  have hl' : Matrix.vecMul (fun j => Ideal.Quotient.mk z (l j)) (jacobianMod z F) = 0 := by
    simpa [hl] using hv
  have hl0 : l j0 ∉ z := fun h => hj0 (by rw [← hl j0]; exact mk_eq_zero_of_mem h)
  obtain ⟨s0, hs0⟩ := exists_det_submatrix_succAbove_ne_zero hpz hF hind j0 l hl0 hl'
  obtain ⟨s, hs, a, q, hq, he⟩ := exists_mul_sum_eq_of_vecMul_eq_zero hpz hF l hl'
  have ha := notMem_of_indepAt_of_mul_sum_eq hpz hind l j0 hl0 hs hq he
  have hinj : Function.Injective
      (Fin.cons 0 (fun k => (s0 k).succ) : Fin (c' + 1) → Fin (N + 1)) := by
    refine Fin.cons_injective_of_injective ?_ ?_
    · rintro ⟨k, hk⟩
      exact Fin.succ_ne_zero _ hk
    · intro x y h
      exact s0.injective (Fin.succ_injective _ h)
  let S : Fin (c' + 1) ↪ Fin (N + 1) := ⟨_, hinj⟩
  refine ⟨S, ?_⟩
  intro hT
  set T := (pDerivationMatrix p z F).submatrix id S with hTdef
  let w : Fin (c' + 1) → IntMvPolynomial N ⧸ z := fun j => (Ideal.Quotient.mk z (s * l j)) ^ p
  have hw := vecMul_pow_mk_eq_smul_single hpz hF l hq he
  have hwT : ∑ k, w k • T k = (Ideal.Quotient.mk z a) ^ p • Pi.single 0 1 := by
    funext k'
    have h1 := congrFun hw (S k')
    simp only [Matrix.vecMul, dotProduct] at h1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hTdef, Matrix.submatrix_apply, id]
    rw [h1]
    cases k' using Fin.cases with
    | zero => simp [S]
    | succ k => simp [S, Fin.succ_ne_zero]
  have hdet := Matrix.det_updateRow_sum T j0 w
  rw [hwT, hT, smul_zero, Matrix.det_succ_row _ j0, Fin.sum_univ_succ] at hdet
  simp only [Matrix.submatrix_updateRow_succAbove, Matrix.updateRow_self, Pi.smul_apply,
    Pi.single_eq_same, Pi.single_eq_of_ne (Fin.succ_ne_zero _), mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one] at hdet
  have hsub : T.submatrix j0.succAbove (Fin.succAbove 0) =
      ((jacobianMod z F).submatrix j0.succAbove s0).map (· ^ p) := by
    ext r k
    simp [hTdef, S, pDerivationMatrix, jacobianMod, pDerivationRow]
  rw [hsub, det_map_pow_eq_pow_det hpz] at hdet
  have hane : Ideal.Quotient.mk z a ≠ 0 := fun h0 => ha (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  exact mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ hane))
    (pow_ne_zero _ hs0) hdet

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DerivationPartialDerivatives
