import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PDerivationMatrix
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DerivationPartialDerivatives

open MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime] {N c : ℕ} {z : Ideal (IntMvPolynomial N)} [z.IsPrime]

theorem indepAt_of_pMinorOut (hpz : (p : IntMvPolynomial N) ∈ z) {F G : Fin c → IntMvPolynomial N} (hF : ∀ j, F j ∈ z)
    (hG : ∀ j, (p : IntMvPolynomial N) * G j = expand p (F j) - F j ^ p) (h : HasPDerivationMinorNotMem p F G z) : IsCotangentLinearIndependent F z := by
  classical
  rw [pMinorOut_iff_exists_det_submatrix_ne_zero F G hG] at h
  obtain ⟨s, hs⟩ := h
  by_contra hn
  obtain ⟨a, ⟨j0, hj0⟩, hq⟩ := exists_sum_mul_mem_sq_of_not_indepAt F z hF hn
  apply hs
  let w : Fin c → IntMvPolynomial N ⧸ z := fun j => (Ideal.Quotient.mk z (a j)) ^ p
  have hw : Matrix.vecMul w (pDerivationMatrix p z F) = 0 := by
    rw [vecMul_eq_sum_smul]; simp only [pDerivationMatrix, w]; rw [← deltaDifferential_sum hpz a F hF, deltaDifferential_eq_zero_of_mem_sq hpz hq]
  have hw0 : w ≠ 0 := by
    intro h0
    have h1 := congrFun h0 j0
    simp only [w, Pi.zero_apply] at h1
    exact hj0 (Ideal.Quotient.eq_zero_iff_mem.mp (pow_eq_zero_iff hp.out.ne_zero |>.mp h1))
  rw [← Matrix.exists_vecMul_eq_zero_iff]
  refine ⟨w, hw0, ?_⟩
  funext k
  have := congrFun hw (s k)
  simpa [Matrix.vecMul, dotProduct] using this

theorem exists_det_submatrix_succAbove_ne_zero (hpz : (p : IntMvPolynomial N) ∈ z) {c' : ℕ} {F : Fin (c' + 1) → IntMvPolynomial N} (hF : ∀ j, F j ∈ z)
    (hind : IsCotangentLinearIndependent F z) (j0 : Fin (c' + 1)) (l : Fin (c' + 1) → IntMvPolynomial N) (hl0 : l j0 ∉ z)
    (hl : Matrix.vecMul (fun j => Ideal.Quotient.mk z (l j)) (jacobianMod z F) = 0) :
    ∃ s0 : Fin c' ↪ Fin N, ((jacobianMod z F).submatrix j0.succAbove s0).det ≠ 0 := by
  classical
  obtain ⟨s, hs, a, q, hq, he⟩ := exists_mul_sum_eq_of_vecMul_eq_zero hpz hF l hl
  have ha := notMem_of_indepAt_of_mul_sum_eq hpz hind l j0 hl0 hs hq he
  by_contra hno
  push Not at hno
  obtain ⟨μ', hμ0, hμ⟩ := exists_ne_zero_vecMul_eq_zero_of_det_submatrix_eq_zero ((jacobianMod z F).submatrix j0.succAbove id)
    (fun s0 => by simpa [Matrix.submatrix_submatrix] using hno s0)
  let μ : Fin (c' + 1) → IntMvPolynomial N ⧸ z := Fin.insertNth j0 0 μ'
  choose m hm using fun j => Ideal.Quotient.mk_surjective (μ j)
  have hμv : Matrix.vecMul (fun j => Ideal.Quotient.mk z (m j)) (jacobianMod z F) = 0 := by
    funext i
    have h1 := congrFun hμ i
    simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id, Pi.zero_apply] at h1 ⊢
    rw [Fin.sum_univ_succAbove _ j0]
    simp only [hm, μ, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, zero_mul, zero_add]
    exact h1
  obtain ⟨k1, hk1⟩ : ∃ k, μ' k ≠ 0 := by
    by_contra h; push Not at h; exact hμ0 (funext h)
  have hm0 : m (j0.succAbove k1) ∉ z := by
    intro h
    apply hk1
    have e1 : μ (j0.succAbove k1) = μ' k1 := by simp [μ]
    rw [← e1, ← hm]
    exact mk_eq_zero_of_mem h
  obtain ⟨s', hs', a', q', hq', he'⟩ := exists_mul_sum_eq_of_vecMul_eq_zero hpz hF m hμv
  have ha' := notMem_of_indepAt_of_mul_sum_eq hpz hind m _ hm0 hs' hq' he'
  have hmj0 : Ideal.Quotient.mk z (m j0) = 0 := by
    rw [hm]; simp [μ]
  refine not_indepAt_of_sum_mul_mem_sq F z (fun j => a' * s * l j - a * s' * m j) j0 ?_ ?_ hind
  · intro h
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul, map_mul, hmj0, mul_zero,
      sub_zero] at h
    have hne : ∀ x : IntMvPolynomial N, x ∉ z → Ideal.Quotient.mk z x ≠ 0 := fun x hx h0 =>
      hx (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    exact mul_ne_zero (mul_ne_zero (hne _ ha') (hne _ hs)) (hne _ hl0) h
  · have : ∑ j, (a' * s * l j - a * s' * m j) * F j =
        a' * (s * ∑ j, l j * F j) - a * (s' * ∑ j, m j * F j) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, he, he', show a' * (p * a + q) - a * (p * a' + q') = a' * q - a * q' by ring]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hq) (Ideal.mul_mem_left _ _ hq')

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DerivationPartialDerivatives
