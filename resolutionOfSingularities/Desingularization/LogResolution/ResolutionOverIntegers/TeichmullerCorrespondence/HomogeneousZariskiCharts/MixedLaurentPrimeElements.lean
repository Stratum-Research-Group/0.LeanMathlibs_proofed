import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.MixedLaurentCoefficients
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
namespace PrimesInMixedLaurentExtension

variable {Λ K₂ K₃ : Type u} [CommRing Λ] [Field K₂] [Field K₃] [Algebra Λ K₂] [Algebra Λ K₃] [Algebra K₂ K₃]
  [IsScalarTower Λ K₂ K₃]

theorem exists_eq_C_mul_of_map_quotient_eq_zero {D : Subalgebra Λ K₂} {ι : Type*} {x : D} {P : MvPolynomial ι D}
    (h : MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {x})) P = 0) : ∃ P', P = MvPolynomial.C x * P' := by
  have h1 : P ∈ RingHom.ker (MvPolynomial.map (σ := ι) (Ideal.Quotient.mk (Ideal.span {x}))) := h
  rw [MvPolynomial.ker_map, Ideal.mk_ker, Ideal.map_span, Set.image_singleton] at h1
  obtain ⟨P', hP'⟩ := Ideal.mem_span_singleton'.1 h1
  exact ⟨P', by rw [← hP', mul_comm]⟩

theorem map_quotient_invertedVarsMonomial_pow_ne_zero {D : Subalgebra Λ K₂} {e₁ e₂ : ℕ} {x : D} (hx : (Ideal.span {x} : Ideal D).IsPrime) (k : ℕ) :
    MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {x})) (invertedVarsMonomial D e₁ e₂ ^ k) ≠ 0 := by
  have := Ideal.Quotient.isDomain (Ideal.span {x})
  rw [map_pow]
  refine pow_ne_zero _ ?_
  rw [invertedVarsMonomial, map_prod]
  rw [Finset.prod_ne_zero_iff]
  intro i _
  rw [MvPolynomial.map_X]
  exact MvPolynomial.X_ne_zero _

theorem mem_span_of_eq_mul_mem_mixedLaurentExtension (D : Subalgebra Λ K₂) {e₁ e₂ : ℕ} {z : Fin (e₁ + e₂) → K₃} (hz : AlgebraicIndependent K₂ z)
    {x : D} (hx : (Ideal.span {x} : Ideal D).IsPrime) (d : D) {c : K₃} (hc : c ∈ mixedLaurentExtension D e₁ e₂ z)
    (hd : algebraMap K₂ K₃ d = algebraMap K₂ K₃ x * c) : d ∈ Ideal.span {x} := by
  have := Ideal.Quotient.isDomain (Ideal.span {x})
  obtain ⟨R, k, hR⟩ := exists_mul_pow_eq_evalCoeffsSubalgebra D hz hc
  have h1 : MvPolynomial.C d * invertedVarsMonomial D e₁ e₂ ^ k = MvPolynomial.C x * R := by
    apply evalCoeffsSubalgebra_injective D hz
    rw [map_mul, map_mul, map_pow, evalCoeffsSubalgebra_invertedVarsMonomial, evalCoeffsSubalgebra_C, evalCoeffsSubalgebra_C, ← hR, hd]; ring
  have hx0 : Ideal.Quotient.mk (Ideal.span {x}) x = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).2 (Ideal.subset_span rfl)
  have h2 := congrArg (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {x}))) h1
  simp only [map_mul, MvPolynomial.map_C, hx0, MvPolynomial.C_0, zero_mul] at h2
  rcases mul_eq_zero.1 h2 with h3 | h3
  · rw [MvPolynomial.C_eq_zero, Ideal.Quotient.eq_zero_iff_mem] at h3; exact h3
  · exact absurd h3 (map_quotient_invertedVarsMonomial_pow_ne_zero hx k)

theorem prime_algebraMap_mixedLaurentExtension (D : Subalgebra Λ K₂) {e₁ e₂ : ℕ} {z : Fin (e₁ + e₂) → K₃} (hz : AlgebraicIndependent K₂ z)
    {x : D} (hx : (Ideal.span {x} : Ideal D).IsPrime) {a b c : K₃} (ha : a ∈ mixedLaurentExtension D e₁ e₂ z)
    (hb : b ∈ mixedLaurentExtension D e₁ e₂ z) (hc : c ∈ mixedLaurentExtension D e₁ e₂ z) (habc : a * b = algebraMap K₂ K₃ x * c) :
    (∃ a' ∈ mixedLaurentExtension D e₁ e₂ z, a = algebraMap K₂ K₃ x * a') ∨ (∃ b' ∈ mixedLaurentExtension D e₁ e₂ z, b = algebraMap K₂ K₃ x * b') := by
  have := Ideal.Quotient.isDomain (Ideal.span {x})
  have hu0 : (∏ i : Fin e₁, z (Fin.castAdd e₂ i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => hz.ne_zero _
  obtain ⟨P, m, hP⟩ := exists_mul_pow_eq_evalCoeffsSubalgebra D hz ha
  obtain ⟨Q, n, hQ⟩ := exists_mul_pow_eq_evalCoeffsSubalgebra D hz hb
  obtain ⟨R, k, hR⟩ := exists_mul_pow_eq_evalCoeffsSubalgebra D hz hc
  have h1 : P * Q * invertedVarsMonomial D e₁ e₂ ^ k = MvPolynomial.C x * R * invertedVarsMonomial D e₁ e₂ ^ (m + n) := by
    apply evalCoeffsSubalgebra_injective D hz
    simp only [map_mul, map_pow, evalCoeffsSubalgebra_invertedVarsMonomial, evalCoeffsSubalgebra_C]
    rw [← hP, ← hQ, ← hR]
    linear_combination ((∏ i : Fin e₁, z (Fin.castAdd e₂ i)) ^ (m + n + k)) * habc
  have hx0 : Ideal.Quotient.mk (Ideal.span {x}) x = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).2 (Ideal.subset_span rfl)
  have h2 := congrArg (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {x}))) h1
  simp only [map_mul, MvPolynomial.map_C, hx0, MvPolynomial.C_0, zero_mul] at h2
  rcases mul_eq_zero.1 h2 with h3 | h3
  · rcases mul_eq_zero.1 h3 with h4 | h4
    · obtain ⟨P', rfl⟩ := exists_eq_C_mul_of_map_quotient_eq_zero h4
      left
      refine ⟨evalCoeffsSubalgebra D z P' * (∏ i : Fin e₁, z (Fin.castAdd e₂ i))⁻¹ ^ m,
        mul_mem (evalCoeffsSubalgebra_mem_mixedLaurentExtension D z P') (pow_mem (inv_prod_mem_mixedLaurentExtension D z) m), ?_⟩
      rw [map_mul, evalCoeffsSubalgebra_C] at hP
      rw [← mul_assoc, ← hP, mul_assoc, ← mul_pow, mul_inv_cancel₀ hu0, one_pow, mul_one]
    · obtain ⟨Q', rfl⟩ := exists_eq_C_mul_of_map_quotient_eq_zero h4
      right
      refine ⟨evalCoeffsSubalgebra D z Q' * (∏ i : Fin e₁, z (Fin.castAdd e₂ i))⁻¹ ^ n,
        mul_mem (evalCoeffsSubalgebra_mem_mixedLaurentExtension D z Q') (pow_mem (inv_prod_mem_mixedLaurentExtension D z) n), ?_⟩
      rw [map_mul, evalCoeffsSubalgebra_C] at hQ
      rw [← mul_assoc, ← hQ, mul_assoc, ← mul_pow, mul_inv_cancel₀ hu0, one_pow, mul_one]
  · exact absurd h3 (map_quotient_invertedVarsMonomial_pow_ne_zero hx k)

end PrimesInMixedLaurentExtension
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
