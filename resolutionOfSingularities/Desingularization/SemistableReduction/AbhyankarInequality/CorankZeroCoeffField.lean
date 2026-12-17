import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.AbhyankarInequality.IndependentResidueGenerator
import Desingularization.SemistableReduction.AbhyankarInequality.LocalMonomializationProperties
open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.ImmediateExtensions
open Desingularization.SemistableReduction.ImmediateExtensions.AbhyankarIndependenceBound

theorem corankZeroCoeffFieldValueBasis_of_newtonHenselPolynomial {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (hw : IsTrivialOnBase k Ω w) (hHensel1 : NewtonHenselPolynomial k Ω w) :
    CorankZeroCoeffFieldValueBasis k Ω w := by
  intro K hK hc
  haveI : Algebra.EssFiniteType k K := hK.1
  obtain ⟨R, S, x0, W0, D, htr, hx0K, hx0, hW0K, hW0, hbound⟩ := exists_hasIndependenceBound_of_not_hasPosCorank hw K hc
  have htor : ∀ a ∈ K, a ≠ 0 → ∃ j, 0 < j ∧ j ≤ D ∧ ∃ γ : Fin R → ℤ, w a ^ j = monomialValue w x0 γ :=
    fun a haK ha => exists_pow_valuation_eq_prod_of_hasIndependenceBound hx0 hW0 hbound a haK ha
  obtain ⟨r, x, hRr, hxK, hx, hspan⟩ := exists_multiplicativelyIndependentValues_basis hx0 hx0K htor
  haveI : Algebra.EssFiniteType k (residueSubfield hw K) := essFiniteType_residueSubfield hw hx0 hW0 hW0K hbound
  obtain ⟨s, W, θ, hWK, hW, hθh, hθsep, htriv, happ, hSs⟩ := exists_algebraicIndependentResidues_separable_generator hw hHensel1 K
  refine ⟨r, s, x, W, θ, hxK, hx, hWK, hθh, hθsep, htriv, ?_, ?_⟩
  · intro a haK ha0
    obtain ⟨α, hα⟩ := hspan a haK ha0
    have hm0 : (∏ i, x i ^ α i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx.1 i)
    have hwm : w (∏ i, x i ^ α i) = w a := by rw [hα, map_prod]; simp only [map_zpow₀]
    have hwa : w a ≠ 0 := by simpa using ha0
    have hu : w (a / ∏ i, x i ^ α i) = 1 := by rw [map_div₀, hwm, div_self hwa]
    have hmK : (∏ i, x i ^ α i) ∈ K := prod_mem fun i _ => zpow_mem (hxK i) _
    obtain ⟨c, hcκ, hc0, hcl⟩ := happ (a / ∏ i, x i ^ α i) (div_mem haK hmK) hu
    refine ⟨c * ∏ i, x i ^ α i, ⟨c, hcκ, hc0, α, rfl⟩, ?_⟩
    have e : a - c * ∏ i, x i ^ α i = (a / ∏ i, x i ^ α i - c) * ∏ i, x i ^ α i := by
      field_simp
    rw [e, map_mul, hwm]
    exact mul_lt_of_lt_one_left (pos_iff_ne_zero.2 hwa) hcl
  · have hS : S ≤ s := hSs S W0 hW0K hW0
    have hint := isIntegral_adjoin_of_trdeg_le_card htr (Sum.elim x W) (fun i => by cases i <;> simp [hxK, hWK])
      (AbhyankarIndependence.algebraicIndependent_sumElim hx hW) (by simp; omega)
    rw [Set.Sum.elim_range] at hint
    exact hint

end Desingularization.SemistableReduction.ImmediateExtensions
