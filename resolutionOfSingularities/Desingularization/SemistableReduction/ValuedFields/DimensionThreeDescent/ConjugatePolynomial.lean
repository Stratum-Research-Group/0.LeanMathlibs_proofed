import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.InvariantMinpoly
open Polynomial Filter Topology
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {S : IntermediateFieldData K} {γ : S.fieldEquiv ≃+* S.fieldEquiv} (hγ : AdmissibleGroup S γ)

noncomputable def AdmissibleGroup.conjugate (P : S.fixingSubgroup[X]) : K[X] :=
  (P.map hγ.extension.toRingHom).map S.fixingSubgroup.subtype

namespace AdmissibleGroup
include hγ

theorem conj_coeff (P : S.fixingSubgroup[X]) (i : ℕ) : (hγ.conjugate P).coeff i = (hγ.extension (P.coeff i) : K) := by
  simp [conjugate, coeff_map]

theorem conj_small {P : S.fixingSubgroup[X]} (hP : finiteSum (P.map S.fixingSubgroup.subtype) 1) : finiteSum (hγ.conjugate P) 1 := fun i => by
  rw [conj_coeff, hγ.extend_isometry]
  have h := hP i
  rwa [coeff_map] at h

theorem conj_reduction {P : S.fixingSubgroup[X]} (hP : finiteSum (P.map S.fixingSubgroup.subtype) 1)
    (hres : ∀ i, ‖(hγ.extension (P.coeff i) : K) - P.coeff i‖ < 1) :
    polynomialReduction (hγ.conjugate P) = polynomialReduction (P.map S.fixingSubgroup.subtype) := by
  refine reduction_ext fun i => ?_
  have h1 := hP i
  rw [coeff_map] at h1
  rw [conj_coeff, coeff_map]
  exact (residue_eq_residue_iff (by rw [hγ.extend_isometry]; exact h1) h1).2 (hres i)

theorem conj_reduction_base {P : S.fixingSubgroup[X]} (hP : finiteSum (P.map S.fixingSubgroup.subtype) 1) (hc : ∀ i, (P.coeff i : K) ∈ S.compositum) :
    polynomialReduction (hγ.conjugate P) = polynomialReduction (P.map S.fixingSubgroup.subtype) :=
  hγ.conj_reduction hP fun i => hγ.extend_restrict_base _ (hc i) (by have h := hP i; rwa [coeff_map] at h)

theorem conj_mul (P Q : S.fixingSubgroup[X]) : hγ.conjugate (P * Q) = hγ.conjugate P * hγ.conjugate Q := by
  simp only [conjugate, Polynomial.map_mul]

theorem conj_monic {P : S.fixingSubgroup[X]} (hP : P.Monic) : (hγ.conjugate P).Monic := (hP.map _).map _

theorem conj_derivative (P : S.fixingSubgroup[X]) : derivative (hγ.conjugate P) = hγ.conjugate (derivative P) := by
  simp only [conjugate, derivative_map]

theorem conj_apply_base {P : S.fixingSubgroup[X]} (hc : ∀ i, (P.coeff i : K) ∈ S.compositum) : MemInverseSet S.compositum (hγ.conjugate P) := fun i => by
  rw [conj_coeff]
  exact hγ.extend_apply_base _ (hc i)

theorem conj_eval (P : S.fixingSubgroup[X]) (t : K) : (hγ.conjugate P).eval t = aeval t (P.map hγ.extension.toRingHom) := by
  rw [conjugate, eval_map_sub]

end AdmissibleGroup

namespace IntermediateFieldData
variable (S : IntermediateFieldData K)

theorem minpoly_monic : S.generatorInField.Monic := monic_of_map S.fixingSubgroup (S.minpoly_map ▸ S.chartGerm)

theorem minpoly_small : finiteSum (S.generatorInField.map S.fixingSubgroup.subtype) 1 := S.minpoly_map ▸ S.g1

theorem derivative_minpoly_small : finiteSum ((derivative S.generatorInField).map S.fixingSubgroup.subtype) 1 := by
  rw [← derivative_map, S.minpoly_map]
  exact seminorm_derivative S.g1

theorem derivative_minpoly_mem_base (n : ℕ) : ((derivative S.generatorInField).coeff n : K) ∈ S.compositum := by
  rw [coeff_derivative, Subfield.coe_mul]
  refine S.compositum.mul_mem (S.minpoly_coeff_mem_base _) ?_
  have h : (((n : S.fixingSubgroup) + 1 : S.fixingSubgroup) : K) = ((n + 1 : ℕ) : K) := by push_cast; rfl
  rw [h]
  exact natCast_mem S.compositum _

theorem cofactor_small_invariantField : finiteSum (S.minpolyPrimitiveElementInvariant.map S.fixingSubgroup.subtype) 1 := S.cofactor_map_invariantField ▸ S.invariantField_spec.2.2.2.2.2.2.2.1

theorem baseCofactor_small : finiteSum (S.minpolyPrimitiveElementCompositumInvariant.map S.fixingSubgroup.subtype) 1 := S.baseCofactor_map ▸ S.base_spec.2.2.2.2.2.2.2.1

theorem intermediate_isClosed : IsClosed (S.invariantField : Set K) :=
  sup_isClosed S.compositum (isClosed_topologicalClosure _) S.base_spec.1 S.base_spec.2.2.1 S.base_unramified.1 S.base_spec.2.1 S.base_spec.2.2.2.2.1
    S.valuation_generator_le_one rfl

theorem cofactor_isUnit : ‖S.minpolyPrimitiveElement.eval S.θ‖ = 1 ∧ ‖(derivative S.minpolyGenerator).eval S.θ‖ = 1 :=
  isUnit_factors S.invariantField_spec.2.2.2.2.2.2.2.2 S.invariantField_spec.2.2.2.1 S.invariantField_spec.2.2.2.2.2.2.2.1 S.valuation_generator_le_one
    S.invariantField_spec.2.2.2.2.1 S.gd

theorem baseCofactor_isUnit : ‖S.minpolyPrimitiveElementCompositum.eval S.θ‖ = 1 ∧ ‖(derivative S.minpolyGeneratorCompositum).eval S.θ‖ = 1 :=
  isUnit_factors S.base_spec.2.2.2.2.2.2.2.2 S.base_spec.2.2.2.1 S.base_spec.2.2.2.2.2.2.2.1 S.valuation_generator_le_one
    S.base_spec.2.2.2.2.1 S.gd

end IntermediateFieldData

namespace AdmissibleGroup
include hγ

theorem conj_root {P Q : S.fixingSubgroup[X]} (hPQ : S.generatorInField = P * Q) (hQ : finiteSum (Q.map S.fixingSubgroup.subtype) 1)
    (hred : polynomialReduction (hγ.conjugate Q) = polynomialReduction (Q.map S.fixingSubgroup.subtype)) (hQu : ‖(Q.map S.fixingSubgroup.subtype).eval S.θ‖ = 1)
    {θ' : K} (h1' : ‖θ'‖ ≤ 1) (hres : Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction θ' = Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction S.θ) (h0 : (hγ.conjugate S.generatorInField).eval θ' = 0) :
    (hγ.conjugate P).eval θ' = 0 := by
  rw [hPQ, conj_mul, eval_mul] at h0
  refine (mul_eq_zero.1 h0).resolve_right fun hz => ?_
  have h := residue_eval (hγ.conj_small hQ) h1'
  rw [hz, residue_zero, hred, hres, ← residue_eval hQ S.valuation_generator_le_one] at h
  exact (residue_ne_zero_iff (norm_eval_le hQ S.valuation_generator_le_one)).2 hQu h.symm

theorem exists_generator (hst : ∀ i, ‖(hγ.extension (S.minpolyPrimitiveElementInvariant.coeff i) : K) - S.minpolyPrimitiveElementInvariant.coeff i‖ < 1) :
    ∃ θ' : K, θ' ∈ S.invariantField ∧ ‖θ' - S.θ‖ < 1 ∧ (hγ.conjugate S.minpolyGeneratorInvariant).eval θ' = 0 ∧ (hγ.conjugate S.minpolyGeneratorCompositumInvariant).eval θ' = 0 := by
  set G := hγ.conjugate S.generatorInField
  have hGm : G.Monic := hγ.conj_monic S.minpoly_monic
  have hGK1 : MemInverseSet S.invariantField G := fun i => S.base_le_intermediate (hγ.conj_apply_base S.minpoly_coeff_mem_base i)
  have hG1 : finiteSum G 1 := hγ.conj_small S.minpoly_small
  have hredG : polynomialReduction G = polynomialReduction S.g := by rw [hγ.conj_reduction_base S.minpoly_small S.minpoly_coeff_mem_base, S.minpoly_map]
  have hredG' : polynomialReduction (derivative G) = polynomialReduction (derivative S.g) := by
    rw [hγ.conj_derivative, hγ.conj_reduction_base S.derivative_minpoly_small S.derivative_minpoly_mem_base, ← derivative_map, S.minpoly_map]
  have e0 : ‖G.eval S.θ‖ < 1 := by
    have h := residue_eval hG1 S.valuation_generator_le_one
    rw [hredG, ← residue_eval S.g1 S.valuation_generator_le_one, S.g0, residue_zero] at h
    exact (residue_eq_zero_iff (norm_eval_le hG1 S.valuation_generator_le_one)).1 h
  have e1 : ‖(derivative G).eval S.θ‖ = 1 := by
    have h := residue_eval (seminorm_derivative hG1) S.valuation_generator_le_one
    rw [hredG', ← residue_eval (seminorm_derivative S.g1) S.valuation_generator_le_one] at h
    have hne : Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction ((derivative S.g).eval S.θ) ≠ 0 :=
      (residue_ne_zero_iff (norm_eval_le (seminorm_derivative S.g1) S.valuation_generator_le_one)).2 S.gd
    rw [← h] at hne
    exact (residue_ne_zero_iff (norm_eval_le (seminorm_derivative hG1) S.valuation_generator_le_one)).1 hne
  obtain ⟨θ', hθ'K1, hθ'0, hθ't⟩ :=
    exists_root_near S.invariantField S.intermediate_isClosed hGm hGK1 hG1 S.generator_mem_intermediate S.valuation_generator_le_one e0 e1
  have h1' : ‖θ'‖ ≤ 1 := by
    have hθ : θ' = (θ' - S.θ) + S.θ := by ring
    rw [hθ]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hθ't.le S.valuation_generator_le_one)
  have hres : Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction θ' = Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction S.θ := (residue_eq_residue_iff h1' S.valuation_generator_le_one).2 hθ't
  refine ⟨θ', hθ'K1, hθ't, ?_, ?_⟩
  · refine hγ.conj_root S.minpoly_eq S.cofactor_small_invariantField (hγ.conj_reduction S.cofactor_small_invariantField hst) ?_ h1' hres hθ'0
    rw [S.cofactor_map_invariantField]
    exact S.cofactor_isUnit.1
  · refine hγ.conj_root S.minpoly_eq_map_base S.baseCofactor_small (hγ.conj_reduction_base S.baseCofactor_small S.baseCofactor_coeff_mem_base) ?_ h1' hres hθ'0
    rw [S.baseCofactor_map]
    exact S.baseCofactor_isUnit.1

end AdmissibleGroup

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements
