import Mathlib

namespace Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular
open IsLocalRing MvPolynomial

theorem pderiv_mem_of_mem_sq {ι R : Type*} [CommRing R] (Q : Ideal (MvPolynomial ι R)) (i : ι)
    {z : MvPolynomial ι R} (hz : z ∈ Q ^ 2) : pderiv i z ∈ Q := by
  rw [pow_two] at hz
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro m hm n hn
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Q.add_mem (Q.mul_mem_right _ hm) (Q.mul_mem_right _ hn)
  · intro x y hx hy; rw [map_add]; exact Q.add_mem hx hy

theorem linearIndependent_toCotangent_of_det_pderiv_notMem {R ι σ : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    (rel : σ → MvPolynomial ι R) (mp : σ → ι)
    (Q : Ideal (MvPolynomial ι R)) [Q.IsPrime] (hrel : ∀ j, rel j ∈ Q)
    (hdet : (Matrix.of fun k j => pderiv (mp k) (rel j)).det ∉ Q)
    (hr : ∀ j, algebraMap _ (Localization.AtPrime Q) (rel j) ∈ maximalIdeal (Localization.AtPrime Q)) :
    LinearIndependent (ResidueField (Localization.AtPrime Q))
      (fun j => (maximalIdeal (Localization.AtPrime Q)).toCotangent ⟨_, hr j⟩) := by
  classical
  set B := Localization.AtPrime Q
  rw [Fintype.linearIndependent_iff]
  intro c hc
  choose b hb using fun j => IsLocalRing.residue_surjective (R := B) (c j)
  obtain ⟨⟨s, hs⟩, hint⟩ := IsLocalization.exist_integer_multiples Q.primeCompl Finset.univ b
  choose a ha using fun j => hint j (Finset.mem_univ j)
  let y : maximalIdeal B := ∑ j, b j • (⟨_, hr j⟩ : maximalIdeal B)
  have hy0 : (maximalIdeal B).toCotangent y = 0 := by
    rw [← hc, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ← hb j, ← ResidueField.algebraMap_eq, algebraMap_smul]
  rw [Ideal.toCotangent_eq_zero] at hy0
  have hy : (y : B) = ∑ j, b j * algebraMap _ B (rel j) := by
    simp [y, smul_eq_mul]; rfl
  have hsum : algebraMap _ B (∑ j, a j * rel j) ∈ (Q ^ 2).map (algebraMap _ B) := by
    rw [Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal]
    have : algebraMap _ B (∑ j, a j * rel j) = algebraMap _ B s * (y : B) := by
      rw [hy, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, ha j, Algebra.smul_def, mul_assoc]
    rw [this]; exact Ideal.mul_mem_left _ _ hy0
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl] at hsum
  obtain ⟨t, ht, htQ⟩ := hsum
  have hrel0 : ∀ j, Ideal.Quotient.mk Q (rel j) = 0 := fun j => Ideal.Quotient.eq_zero_iff_mem.mpr (hrel j)
  have hk : ∀ k, ∑ j, Ideal.Quotient.mk Q (pderiv (mp k) (rel j)) * Ideal.Quotient.mk Q (a j) = 0 := by
    intro k
    have h1 := Ideal.Quotient.eq_zero_iff_mem.mpr (pderiv_mem_of_mem_sq Q (mp k) htQ)
    have ht0 : Ideal.Quotient.mk Q t ≠ 0 := by
      rw [Ne, Ideal.Quotient.eq_zero_iff_mem]; exact ht
    simp only [Derivation.leibniz, map_sum, smul_eq_mul, map_add, map_mul, hrel0, mul_zero,
      zero_mul, add_zero, Finset.sum_const_zero] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h ht0
    · rw [← h]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  let M := (Ideal.Quotient.mk Q).mapMatrix (Matrix.of fun k j => pderiv (mp k) (rel j))
  have hM : M.det ≠ 0 := by
    rw [← RingHom.map_det, Ne, Ideal.Quotient.eq_zero_iff_mem]; exact hdet
  have hv : M.mulVec (fun j => Ideal.Quotient.mk Q (a j)) = 0 := by
    ext k; simpa [M, Matrix.mulVec, dotProduct] using hk k
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hM hv
  intro j
  have haj : a j ∈ Q := Ideal.Quotient.eq_zero_iff_mem.mp (congrFun h0 j)
  have hbm : b j ∈ maximalIdeal B := by
    have h2 : algebraMap _ B (a j) ∈ maximalIdeal B :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff B Q _).mpr haj
    rw [ha j, Algebra.smul_def] at h2
    exact (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units B (⟨s, hs⟩ : Q.primeCompl))).mp h2
  rw [← hb j, IsLocalRing.residue_eq_zero_iff]; exact hbm

end Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular
