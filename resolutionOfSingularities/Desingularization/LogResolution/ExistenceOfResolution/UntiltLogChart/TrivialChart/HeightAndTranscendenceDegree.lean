import Desingularization.MathlibCompat.RingHom
import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.CommutativeAlgebra.KrullDimAndTrdeg
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GlobalDimensionFormula.GlobalDimensionFormula
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.HeightAndTranscendenceDegree
section

open MvPolynomial

attribute [local instance] MvPolynomial.algebraMvPolynomial

section
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.isAlgebraic_of_mul {y : A} (c x : R) (hc : c ≠ 0) (h : algebraMap R A c * y = algebraMap R A x) :
    IsAlgebraic R y := by
  refine ⟨Polynomial.C c * Polynomial.X - Polynomial.C x, fun h0 => hc ?_, ?_⟩
  · have := congrArg (Polynomial.coeff · 1) h0
    simpa [Polynomial.coeff_C] using this
  · simp [h]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.trdeg_int_eq_of_isAlgebraic (B C : Type) [CommRing B] [CommRing C] [NoZeroDivisors C] [Algebra B C]
    [FaithfulSMul ℤ B] [FaithfulSMul B C] [Algebra.IsAlgebraic B C] :
    Algebra.trdeg ℤ C = Algebra.trdeg ℤ B := by
  have := trdeg_add_eq ℤ B (A := C)
  rw [trdeg_eq_zero (R := B) (A := C), add_zero] at this
  exact this.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.height_add_trdeg_residueField_eq {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℤ)) [hqp : q.IsPrime]
    (hq : ∀ c : ℤ, c ≠ 0 → MvPolynomial.C c ∉ q) :
    ∃ h d : ℕ, q.height = h ∧ Algebra.trdeg ℤ q.ResidueField = d ∧ h + d = n := by
  set M : Submonoid (MvPolynomial (Fin n) ℤ) := (nonZeroDivisors ℤ).map (C (σ := Fin n)) with hM
  have hloc : IsLocalization M (MvPolynomial (Fin n) ℚ) := MvPolynomial.isLocalization _ _
  have hdis : Disjoint (M : Set (MvPolynomial (Fin n) ℤ)) (q : Set (MvPolynomial (Fin n) ℤ)) := by
    rw [Set.disjoint_left]; rintro _ ⟨c, hc, rfl⟩ hcq
    exact hq c (nonZeroDivisors.ne_zero hc) hcq
  set q' := q.map (algebraMap (MvPolynomial (Fin n) ℤ) (MvPolynomial (Fin n) ℚ)) with hq'def
  have hq' : q'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M _ q hqp hdis
  have hht : q'.height = q.height := IsLocalization.height_map_of_disjoint M q hdis
  obtain ⟨h, d, hh, hd, hs⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GlobalDimensionFormula.dimension_formula ℚ (MvPolynomial (Fin n) ℚ) n
    (by rw [_root_.Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.trdeg_fractionRing, MvPolynomial.trdeg_of_isDomain]; simp) q' hq'
  refine ⟨h, d, hht ▸ hh, ?_, hs⟩
  rw [_root_.Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.trdeg_fractionRing] at hd
  have hinj0 : Function.Injective (algebraMap ℤ (MvPolynomial (Fin n) ℤ ⧸ q)) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra h0
    apply hq c h0
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa [Ideal.Quotient.mk_algebraMap] using hc
  have : FaithfulSMul ℤ (MvPolynomial (Fin n) ℤ ⧸ q) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj0
  have hcomap : q'.comap (algebraMap (MvPolynomial (Fin n) ℤ) (MvPolynomial (Fin n) ℚ)) = q :=
    IsLocalization.under_map_of_isPrime_disjoint M _ hqp hdis
  have : FaithfulSMul (MvPolynomial (Fin n) ℤ ⧸ q) (MvPolynomial (Fin n) ℚ ⧸ q') := by
    rw [faithfulSMul_iff_algebraMap_injective, RingHom.injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.algebraMap_quotient_map_quotient, Ideal.Quotient.eq_zero_iff_mem] at hx
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hcomap]
    exact hx
  have : Algebra.IsAlgebraic (MvPolynomial (Fin n) ℤ ⧸ q) (MvPolynomial (Fin n) ℚ ⧸ q') := by
    constructor
    intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨⟨x, m⟩, rfl⟩ := IsLocalization.mk'_surjective M z
    obtain ⟨c, hc, hcm⟩ := m.2
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.isAlgebraic_of_mul (Ideal.Quotient.mk q (m : MvPolynomial (Fin n) ℤ))
      (Ideal.Quotient.mk q x) ?_ ?_
    · rw [Ne, Ideal.Quotient.eq_zero_iff_mem, ← hcm]
      exact hq c (nonZeroDivisors.ne_zero hc)
    · rw [Ideal.Quotient.algebraMap_quotient_map_quotient,
        Ideal.Quotient.algebraMap_quotient_map_quotient, ← map_mul, IsLocalization.mk'_spec']
  have e1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.trdeg_int_eq_of_isAlgebraic (MvPolynomial (Fin n) ℤ ⧸ q) (MvPolynomial (Fin n) ℚ ⧸ q')
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  let C := MvPolynomial (Fin n) ℚ ⧸ q'
  letI : FaithfulSMul ℚ C :=
    (faithfulSMul_iff_algebraMap_injective ℚ C).2 (algebraMap ℚ C).injective
  have e2 := trdeg_add_eq ℤ ℚ (A := C)
  rw [trdeg_eq_zero (R := ℤ) (A := ℚ), zero_add, hd] at e2
  have : Algebra.IsAlgebraic (MvPolynomial (Fin n) ℤ ⧸ q) q.ResidueField :=
    IsLocalization.isAlgebraic q.ResidueField (nonZeroDivisors (MvPolynomial (Fin n) ℤ ⧸ q))
  have e3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.trdeg_int_eq_of_isAlgebraic (MvPolynomial (Fin n) ℤ ⧸ q) q.ResidueField
  convert e3.trans (e1.symm.trans e2.symm) using 2
  exact Subsingleton.elim _ _

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.HeightAndTranscendenceDegree
