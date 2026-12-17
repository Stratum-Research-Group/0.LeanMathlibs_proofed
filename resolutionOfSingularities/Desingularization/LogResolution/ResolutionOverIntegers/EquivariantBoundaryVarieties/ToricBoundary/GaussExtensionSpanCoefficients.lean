import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RelativeSpanRadical
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointCoaction Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussDescent MvPolynomial IsLocalRing
universe u

theorem eq_zero_of_mul_eq_zero_of_isUnit_coeff : ∀ (n : ℕ) {A : Type*} [CommRing A] (b : MvPolynomial (Fin n) A),
    (∃ α, IsUnit (b.coeff α)) → ∀ F : MvPolynomial (Fin n) A, F * b = 0 → F = 0
  | 0, A, _, b, ⟨α, hα⟩, F, hF => by
    have hα0 : α = 0 := Subsingleton.elim _ _
    subst hα0
    have hb : b = C (b.coeff 0) := b.eq_C_of_isEmpty
    have e : F * C (b.coeff 0) * C ((hα.unit⁻¹ : Aˣ) : A) = F := by
      rw [mul_assoc, ← C_mul, IsUnit.mul_val_inv, C_1, mul_one]
    rw [← e, ← hb, hF, zero_mul]
  | n + 1, A, _, b, ⟨α, hα⟩, F, hF => by
    let φ := finSuccEquiv A n
    have hc : ((φ b).coeff (α 0)).coeff (Finsupp.tail α) = b.coeff α := by
      rw [finSuccEquiv_coeff_coeff, Finsupp.cons_tail]
    have ih := eq_zero_of_mul_eq_zero_of_isUnit_coeff n ((φ b).coeff (α 0)) ⟨Finsupp.tail α, by rw [hc]; exact hα⟩
    have hnz : φ b ∈ nonZeroDivisors (Polynomial (MvPolynomial (Fin n) A)) := by
      rw [Polynomial.mem_nonZeroDivisors_iff]
      intro a ha
      apply ih
      have := congrArg (fun P => Polynomial.coeff P (α 0)) ha
      simpa [Polynomial.coeff_smul, mul_comm] using this
    have h2 : φ F * φ b = 0 := by rw [← map_mul, hF, map_zero]
    have h3 : φ F = 0 := (mem_nonZeroDivisors_iff.1 hnz).2 _ h2
    exact φ.injective (by rw [h3, map_zero])

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ}
variable (R : Subalgebra k K) [IsLocalRing R]

theorem span_le_gaussExtendIdeal (J : Ideal R) :
    Submodule.span (gaussPoint (j := j) R) (algebraMap K (RationalFunctionField K j) '' ((↑) '' (J : Set R))) ≤ gaussExtendIdeal R J := by
  rw [Submodule.span_le]
  rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
  exact ⟨C i, 1, reduction_one_ne_zero R, Ideal.mem_map_of_mem _ hi, by rw [map_one, div_one, evalPolynomial_C]⟩

theorem coeff_mem_of_evalPolynomial_mem_spanIn (J : Ideal R) (F : MvPolynomial (Fin j) R)
    (h : evalPolynomial R F ∈ spanIn (gaussPoint (j := j) R) (algebraMap K (RationalFunctionField K j) '' ((↑) '' (J : Set R)))) (α : Fin j →₀ ℕ) :
    F.coeff α ∈ J := by
  obtain ⟨a, b, hb, ha, e⟩ := span_le_gaussExtendIdeal R J h
  have e2 : F * b = a := by
    apply evalPolynomial_injective R
    rw [map_mul, e, div_mul_cancel₀ _ (evalPolynomial_ne_zero_of_reduction_ne_zero R hb)]
  let q := MvPolynomial.map (σ := Fin j) (Ideal.Quotient.mk J)
  have hqa : q a = 0 := by
    have : a ∈ RingHom.ker q := by rw [MvPolynomial.ker_map, Ideal.mk_ker]; exact ha
    exact this
  obtain ⟨β, hβ⟩ := exists_isUnit_coeff_of_reduction_ne_zero R hb
  have hF : q F = 0 := by
    apply eq_zero_of_mul_eq_zero_of_isUnit_coeff j (q b) ⟨β, by rw [coeff_map]; exact hβ.map _⟩
    rw [← map_mul, e2, hqa]
  have := congrArg (coeff α) hF
  rw [coeff_map, MvPolynomial.coeff_zero_apply, Ideal.Quotient.eq_zero_iff_mem] at this
  exact this

theorem mem_spanIn_maximalIdeal_of_mem_nonUnitsIn {x : RationalFunctionField K j} (hx : x ∈ nonUnitsIn (gaussPoint (j := j) R)) :
    x ∈ spanIn (gaussPoint (j := j) R) (algebraMap K (RationalFunctionField K j) '' ((↑) '' ((maximalIdeal R : Ideal R) : Set R))) := by
  obtain ⟨⟨a, b, hb, rfl⟩, hnu⟩ := hx
  have ha : reduction R a = 0 := by
    by_contra ha; exact hnu (isUnitIn_gaussPoint_div R ha hb)
  have hco : ∀ α, a.coeff α ∈ maximalIdeal R := fun α => by
    have := congrArg (coeff α) ha
    rw [reduction, coeff_map, MvPolynomial.coeff_zero_apply, residue_eq_zero_iff] at this
    exact this
  conv => arg 2; rw [a.as_sum]
  rw [map_sum, Finset.sum_div]
  refine Submodule.sum_mem _ fun α _ => ?_
  have e : evalPolynomial R (MvPolynomial.monomial α (a.coeff α)) / evalPolynomial R b =
      (evalPolynomial R (MvPolynomial.monomial α 1) / evalPolynomial R b) * algebraMap K (RationalFunctionField K j) ((a.coeff α : R) : K) := by
    rw [← evalPolynomial_C, ← mul_div_right_comm, ← map_mul, mul_comm, C_mul_monomial, mul_one]
  rw [e]
  exact mul_mem_spanIn (div_mem_gaussPoint R hb) ⟨_, ⟨_, hco α, rfl⟩, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointRegularity
