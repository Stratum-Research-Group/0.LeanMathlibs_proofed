import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib

open Matrix

namespace LargeCharacteristic

namespace LimitLemma

theorem genericPairing_det_updateRow {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (i0 : Fin n) (v : Fin n → R) :
    (M.updateRow i0 v).det = ∑ l, v l * M.adjugate l i0 := by
  have h1 : (M.updateRow i0 v).det = cramer Mᵀ v i0 := by
    rw [cramer_apply, ← det_transpose (M.updateRow i0 v)]
    congr 1
    ext i j
    simp only [transpose_apply, updateRow_apply, updateCol_apply]
  rw [h1, cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun l _ => by rw [transpose_apply, mul_comm]

theorem genericPairing_det_updateRow_one {R : Type*} [CommRing R] {n : ℕ} (l0 : Fin n)
    (v : Fin n → R) : ((1 : Matrix (Fin n) (Fin n) R).updateRow l0 v).det = v l0 := by
  rw [genericPairing_det_updateRow, adjugate_one]
  simp [Matrix.one_apply]

private theorem genericPairing_poly_ne_zero {F : Type*} [Field F] {n : ℕ} (i0 : Fin n)
    (ℓ : Fin n → F) (hℓ : ℓ ≠ 0) :
    ((Matrix.of fun i j => (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin n) F)).updateRow i0
      (fun l => MvPolynomial.C (ℓ l))).det ≠ 0 := by
  classical
  obtain ⟨l0, hl0⟩ : ∃ l0, ℓ l0 ≠ 0 := by
    by_contra h
    exact hℓ (funext fun l => by_contra fun hl => h ⟨l, hl⟩)
  set σ : Equiv.Perm (Fin n) := Equiv.swap i0 l0
  set z : Fin n × Fin n → F := fun ij => if ij.2 = σ ij.1 then 1 else 0
  intro hQ
  have he := congrArg (MvPolynomial.eval z) hQ
  rw [RingHom.map_det, map_zero] at he
  have hM : (MvPolynomial.eval z).mapMatrix ((Matrix.of fun i j =>
      (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin n) F)).updateRow i0
        (fun l => MvPolynomial.C (ℓ l))) =
      (Matrix.of fun i j => if j = σ i then (1 : F) else 0).updateRow i0 ℓ := by
    ext i j
    by_cases hi : i = i0
    · subst hi
      simp
    · simp [updateRow_ne hi, z]
  rw [hM] at he
  have hperm : ((Matrix.of fun i j => if j = σ i then (1 : F) else 0).updateRow i0 ℓ).submatrix σ id =
      (1 : Matrix (Fin n) (Fin n) F).updateRow l0 ℓ := by
    ext i j
    by_cases hi : i = l0
    · subst hi
      simp [σ, Equiv.swap_apply_right]
    · have hs : σ i ≠ i0 := by
        intro h
        apply hi
        have h' := congrArg σ h
        simpa [σ, Equiv.swap_apply_self, Equiv.swap_apply_left] using h'
      simp only [submatrix_apply, id, updateRow_ne hs, updateRow_ne hi, of_apply, Matrix.one_apply,
        σ, Equiv.swap_apply_self]
      by_cases hij : j = i
      · simp [hij]
      · simp [hij, Ne.symm hij]
  have h2 := det_permute σ ((Matrix.of fun i j => if j = σ i then (1 : F) else 0).updateRow i0 ℓ)
  rw [hperm, genericPairing_det_updateRow_one, he, mul_zero] at h2
  exact hl0 h2

theorem genericPairing_det_ne_zero {F L : Type*} [Field F] [CommRing L] [IsDomain L]
    [Algebra F L] {n : ℕ} (g : Matrix (Fin n) (Fin n) L)
    (hg : AlgebraicIndependent F (fun ij : Fin n × Fin n => g ij.1 ij.2)) (i0 : Fin n)
    (ℓ : Fin n → F) (hℓ : ℓ ≠ 0) :
    (g.updateRow i0 (fun l => algebraMap F L (ℓ l))).det ≠ 0 := by
  classical
  have hinj := (algebraicIndependent_iff_injective_aeval.1 hg)
  have key : MvPolynomial.aeval (fun ij : Fin n × Fin n => g ij.1 ij.2)
      ((Matrix.of fun i j => (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin n) F)).updateRow
        i0 (fun l => MvPolynomial.C (ℓ l))).det =
      (g.updateRow i0 (fun l => algebraMap F L (ℓ l))).det := by
    rw [← AlgHom.coe_toRingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases hi : i = i0
    · subst hi
      simp
    · simp [updateRow_ne hi]
  rw [← key]
  intro h0
  exact genericPairing_poly_ne_zero i0 ℓ hℓ (hinj (h0.trans (map_zero _).symm))

theorem genericPairing_det_g_ne_zero {F L : Type*} [Field F] [CommRing L] [IsDomain L]
    [Algebra F L] {n : ℕ} (g : Matrix (Fin n) (Fin n) L)
    (hg : AlgebraicIndependent F (fun ij : Fin n × Fin n => g ij.1 ij.2)) : g.det ≠ 0 := by
  classical
  have hinj := algebraicIndependent_iff_injective_aeval.1 hg
  have key : MvPolynomial.aeval (fun ij : Fin n × Fin n => g ij.1 ij.2)
      (Matrix.of fun i j => (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin n) F)).det =
      g.det := by
    rw [← AlgHom.coe_toRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp
  have hne : (Matrix.of fun i j =>
      (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin n) F)).det ≠ 0 := by
    intro h
    have h1 := congrArg
      (MvPolynomial.eval (fun ij : Fin n × Fin n => if ij.1 = ij.2 then (1 : F) else 0)) h
    rw [RingHom.map_det, map_zero] at h1
    have hM : (MvPolynomial.eval (fun ij : Fin n × Fin n => if ij.1 = ij.2 then (1 : F) else 0)).mapMatrix
        (Matrix.of fun i j => (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin n) F)) = 1 := by
      ext i j
      simp [Matrix.one_apply]
    rw [hM, det_one] at h1
    exact one_ne_zero h1
  rw [← key]
  intro h0
  exact hne (hinj (h0.trans (map_zero _).symm))

theorem genericPairing_ne_zero {F L : Type*} [Field F] [Field L] [Algebra F L] {n : ℕ}
    (g : Matrix (Fin n) (Fin n) L)
    (hg : AlgebraicIndependent F (fun ij : Fin n × Fin n => g ij.1 ij.2))
    (ℓ : Fin n → F) (hℓ : ℓ ≠ 0) (i0 : Fin n) :
    ∑ l, algebraMap F L (ℓ l) * g⁻¹ l i0 ≠ 0 := by
  classical
  have hdet := genericPairing_det_g_ne_zero g hg
  have hsum : ∑ l, algebraMap F L (ℓ l) * g⁻¹ l i0 =
      Ring.inverse g.det * (g.updateRow i0 (fun l => algebraMap F L (ℓ l))).det := by
    rw [genericPairing_det_updateRow, Finset.mul_sum, inv_def]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hsum, Ring.inverse_eq_inv']
  exact mul_ne_zero (inv_ne_zero hdet) (genericPairing_det_ne_zero g hg i0 ℓ hℓ)

theorem genericPairing_powerSeries_algebraicIndependent {k₀ k₁ : Type*} [Field k₀] [Field k₁]
    (j : k₀ →+* k₁) {ι : Type*} {u : ι → k₁}
    (hu : letI := j.toAlgebra; AlgebraicIndependent k₀ u) :
    letI := (PowerSeries.map j).toAlgebra
    AlgebraicIndependent (PowerSeries k₀) (fun i => (PowerSeries.C (u i) : PowerSeries k₁)) := by
  classical
  let _ := j.toAlgebra
  let _ := (PowerSeries.map j).toAlgebra
  rw [algebraicIndependent_iff] at hu ⊢
  intro P hP
  have hprod : ∀ d : ι →₀ ℕ, (d.prod fun i e => (PowerSeries.C (u i) : PowerSeries k₁) ^ e) =
      PowerSeries.C (d.prod fun i e => u i ^ e) := by
    intro d
    rw [map_finsuppProd]
    simp [map_pow]
  rw [MvPolynomial.as_sum P, map_sum] at hP
  simp_rw [MvPolynomial.aeval_monomial, hprod] at hP
  have hcoef : ∀ m : ℕ, (∑ d ∈ P.support,
      MvPolynomial.monomial d (PowerSeries.coeff m (MvPolynomial.coeff d P)) : MvPolynomial ι k₀) = 0 := by
    intro m
    apply hu
    have h1 := congrArg (PowerSeries.coeff m) hP
    rw [map_zero, map_sum] at h1
    rw [map_sum, ← h1]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.aeval_monomial, PowerSeries.coeff_mul_C, RingHom.algebraMap_toAlgebra,
      RingHom.algebraMap_toAlgebra, PowerSeries.coeff_map]
  ext d m
  have h2 := congrArg (MvPolynomial.coeff d) (hcoef m)
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single d] at h2
  · simpa using h2
  · intro b _ hb
    rw [MvPolynomial.coeff_monomial, if_neg hb]
  · intro hd
    rw [MvPolynomial.notMem_support_iff] at hd
    simp [hd]

end LimitLemma

end LargeCharacteristic
