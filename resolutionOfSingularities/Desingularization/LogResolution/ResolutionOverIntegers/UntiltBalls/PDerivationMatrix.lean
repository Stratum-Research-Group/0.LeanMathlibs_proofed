import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PDerivationDifferential
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.DerivationCriterionCharP
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.DetSubmatrixLinearIndependent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CotangentDependenceCharP
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DerivationPartialDerivatives

open MvPolynomial

variable (p : ℕ) [hp : Fact p.Prime] {N c : ℕ} (z : Ideal (IntMvPolynomial N)) [z.IsPrime]

noncomputable def pDerivationMatrix (F : Fin c → IntMvPolynomial N) : Matrix (Fin c) (Fin (N + 1)) (IntMvPolynomial N ⧸ z) :=
  fun j => pDerivationRow p z (F j)

noncomputable def jacobianMod (F : Fin c → IntMvPolynomial N) : Matrix (Fin c) (Fin N) (IntMvPolynomial N ⧸ z) :=
  fun j i => Ideal.Quotient.mk z (pderiv i (F j))

theorem vecMul_eq_sum_smul {R : Type*} [CommRing R] {m n : ℕ} (v : Fin m → R) (A : Matrix (Fin m) (Fin n) R) :
    Matrix.vecMul v A = ∑ j, v j • A j := by
  funext k
  simp [Matrix.vecMul, dotProduct, Finset.sum_apply]

variable {p z}

theorem pMinorOut_iff_exists_det_submatrix_ne_zero (F G : Fin c → IntMvPolynomial N) (hG : ∀ j, (p : IntMvPolynomial N) * G j = expand p (F j) - F j ^ p) :
    HasPDerivationMinorNotMem p F G z ↔ ∃ s : Fin c ↪ Fin (N + 1), ((pDerivationMatrix p z F).submatrix id s).det ≠ 0 := by
  have key : ∀ s : Fin c ↪ Fin (N + 1), Ideal.Quotient.mk z (Matrix.det (Matrix.of fun j k =>
      Fin.cases (G j) (fun i => MvPolynomial.pderiv i (F j) ^ p) (s k))) =
      ((pDerivationMatrix p z F).submatrix id s).det := by
    intro s
    rw [RingHom.map_det]
    congr 1
    ext j k
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
      id, pDerivationMatrix]
    generalize s k = m
    cases m using Fin.cases with
    | zero => simp [pDerivationRow, eq_delta_of_natCast_mul_eq p (hG j)]
    | succ i => simp [pDerivationRow]
  unfold HasPDerivationMinorNotMem
  refine exists_congr fun s => ?_
  rw [← key, Ne, Ideal.Quotient.eq_zero_iff_mem]

theorem exists_mul_sum_eq_of_vecMul_eq_zero (hpz : (p : IntMvPolynomial N) ∈ z) {F : Fin c → IntMvPolynomial N} (hF : ∀ j, F j ∈ z) (l : Fin c → IntMvPolynomial N)
    (hl : Matrix.vecMul (fun j => Ideal.Quotient.mk z (l j)) (jacobianMod z F) = 0) :
    ∃ s ∉ z, ∃ a : IntMvPolynomial N, ∃ q ∈ z ^ 2, s * ∑ j, l j * F j = p * a + q := by
  apply exists_mul_eq_prime_mul_add_mem_sq_of_pderiv_mem p z hpz _ (z.sum_mem fun j _ => z.mul_mem_left _ (hF j))
  intro i
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have h := congrFun hl i
  simp only [Matrix.vecMul, dotProduct, jacobianMod, Pi.zero_apply] at h
  simp only [map_sum, pderiv_mul, map_add, map_mul, mk_eq_zero_of_mem (hF _), mul_zero, zero_add]
  rw [← h]

theorem notMem_of_indepAt_of_mul_sum_eq (hpz : (p : IntMvPolynomial N) ∈ z) {F : Fin c → IntMvPolynomial N} (hind : IsCotangentLinearIndependent F z) (l : Fin c → IntMvPolynomial N)
    (j0 : Fin c) (hl0 : l j0 ∉ z) {s : IntMvPolynomial N} (hs : s ∉ z) {a q : IntMvPolynomial N} (hq : q ∈ z ^ 2)
    (he : s * ∑ j, l j * F j = p * a + q) : a ∉ z := by
  intro ha
  have hsum : ∑ j, s * l j * F j = p * a + q := by
    rw [← he, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  refine not_indepAt_of_sum_mul_mem_sq F z (fun j => s * l j) j0
    (fun h => (Ideal.IsPrime.mem_or_mem inferInstance h).elim hs hl0) ?_ hind
  rw [hsum]
  refine Ideal.add_mem _ ?_ hq
  rw [pow_two]
  exact Ideal.mul_mem_mul hpz ha

theorem vecMul_pow_mk_eq_smul_single (hpz : (p : IntMvPolynomial N) ∈ z) {F : Fin c → IntMvPolynomial N} (hF : ∀ j, F j ∈ z) (l : Fin c → IntMvPolynomial N)
    {s a q : IntMvPolynomial N} (hq : q ∈ z ^ 2) (he : s * ∑ j, l j * F j = p * a + q) :
    Matrix.vecMul (fun j => (Ideal.Quotient.mk z (s * l j)) ^ p) (pDerivationMatrix p z F) =
      (Ideal.Quotient.mk z a) ^ p • Pi.single 0 1 := by
  rw [vecMul_eq_sum_smul]
  simp only [pDerivationMatrix]
  rw [← deltaDifferential_sum hpz _ _ hF]
  have hsum : ∑ j, s * l j * F j = a * p + q := by
    rw [mul_comm a, ← he, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  rw [hsum, deltaDifferential_add hpz (z.mul_mem_left _ hpz) (Ideal.pow_le_self two_ne_zero hq), deltaDifferential_mul hpz _ hpz,
    deltaDifferential_natCast hpz, deltaDifferential_eq_zero_of_mem_sq hpz hq, add_zero]

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DerivationPartialDerivatives
