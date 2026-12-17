import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.PolynomialFamilyDefs

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields

section
variable {k : Type u} [Field k] {E : Type u} [Field E] [Algebra k E]

theorem isAlgebraic_algebraAdjoin_of_isAlgebraic_adjoin (S : Set E) {z : E}
    (hz : IsAlgebraic (IntermediateField.adjoin k S) z) : IsAlgebraic (Algebra.adjoin k S) z := by
  let _ : Algebra (Algebra.adjoin k S) (IntermediateField.adjoin k S) :=
    (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin k S)).toRingHom.toAlgebra
  have : IsScalarTower (Algebra.adjoin k S) (IntermediateField.adjoin k S) E :=
    IsScalarTower.of_algebraMap_eq (congrFun rfl)
  have : Algebra.IsAlgebraic (Algebra.adjoin k S) (IntermediateField.adjoin k S) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨r, hr, s, hs, hx⟩ := IntermediateField.mem_adjoin_iff_div.1 x.2
    by_cases hs0 : s = 0
    · have : x = 0 := Subtype.ext (by rw [hx, hs0, div_zero]; rfl)
      rw [this]; exact isAlgebraic_zero
    refine ⟨Polynomial.C ⟨s, hs⟩ * Polynomial.X - Polynomial.C ⟨r, hr⟩, ?_, ?_⟩
    · intro h0
      have := congrArg (Polynomial.coeff · 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, if_pos,
        Polynomial.coeff_zero] at this
      simp at this
      exact hs0 (by simpa using congrArg Subtype.val this)
    · apply Subtype.ext
      simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, ZeroMemClass.coe_zero,
        AddSubgroupClass.coe_sub, MulMemClass.coe_mul]
      change s * (x : E) - r = 0
      rw [hx]; field_simp; ring
  exact IsAlgebraic.restrictScalars (R := Algebra.adjoin k S) (S := IntermediateField.adjoin k S) hz

theorem trdeg_eq_of_isSeparatingTranscendenceBasis {n : ℕ} (u : Fin n → E) (hu : IsSeparatingTranscendenceBasis k u) : Algebra.trdeg k E = n := by
  have hb : IsTranscendenceBasis k u := by
    refine (hu.1.isTranscendenceBasis_iff_isAlgebraic).2 ⟨fun y => ?_⟩
    exact isAlgebraic_algebraAdjoin_of_isAlgebraic_adjoin _ (hu.2 y).isIntegral.isAlgebraic
  have := hb.lift_cardinalMk_eq_trdeg
  simpa using this.symm

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields
