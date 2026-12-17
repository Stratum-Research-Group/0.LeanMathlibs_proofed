import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.IndexSetSup
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.GeneratorRepr
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.Flag
open Polynomial Filter Topology
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

namespace Flag
variable {S : IntermediateFieldData K} {N : ℕ} (W : Flag S N)

theorem span_eq_cohomology {v : K} (hv : v ∈ Submodule.span S.P (Set.range W.w)) : v ∈ S.subgroup := by
  obtain ⟨e, -, rfl⟩ := W.span_representatives Set.univ (by rwa [Set.image_univ])
  exact Subfield.sum_mem _ fun k _ => Subfield.mul_mem _ (S.p_le_subgroup (e k).2) (W.w_mem k)

theorem residueBasis_mem (hPK1 : S.P ≤ S.invariantField) {v : K} (hv : v ∈ Submodule.span S.P (Set.range W.w)) (hv1 : ‖v‖ ≤ 1) :
    S.residueBasis v (W.span_eq_cohomology hv) hv1 ∈ IntermediateField.adjoin (S.residueField hPK1) (Set.range W.weightBound) := by
  obtain ⟨e, -, hve⟩ := W.span_representatives Set.univ (by rwa [Set.image_univ])
  have he1 : ∀ k, ‖(e k : K)‖ ≤ 1 := fun k => by
    have := W.orth e k
    rw [← hve] at this
    exact this.trans hv1
  have hek : ∀ k, Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (e k : K) ∈ residueSet S.invariantField := fun k => residue_mem_subring (hPK1 (e k).2) (he1 k)
  set c : Fin N → S.residueField hPK1 := fun k => Subtype.mk (S.residueBasis (e k : K) (S.p_le_subgroup (e k).2) (he1 k))
    ((S.mem_residueField hPK1 _).2 (hek k))
  have heq : S.residueBasis v (W.span_eq_cohomology hv) hv1 = ∑ k, c k • W.weightBound k := by
    apply Subtype.ext
    rw [IntermediateFieldData.coe_sum_of_linearIndependent, IntermediateFieldData.coe_basis]
    conv_lhs => rw [hve]
    rw [residue_sum _ _ fun k _ => by rw [norm_mul]; exact mul_le_one₀ (he1 k) (norm_nonneg _) (W.w_one k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [IntermediateFieldData.coe_smul_residueField, residue_mul (he1 k) (W.w_one k)]
    rfl
  rw [heq]
  exact IntermediateField.sum_mem _ fun k _ => IntermediateField.smul_mem _
    (IntermediateField.subset_adjoin _ _ (Set.mem_range_self k))

end Flag

namespace Flag
variable {S : IntermediateFieldData K} {N : ℕ} (W : Flag S N)

theorem mem_of_le (hPK1 : S.P ≤ S.invariantField) (F : ReductionData S) (a : Fin F.m) {D : ℕ} (n d : Fin D → K)
    (hn : ∀ j, n j ∈ Submodule.span S.P (Set.range W.w))
    (hd : ∀ j, d j ∈ Submodule.span S.P (Set.range W.w)) (hn1 : ∀ j, ‖n j‖ ≤ 1) (hd1 : ∀ j, ‖d j‖ = 1)
    (hx : Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (F.point a) = ∑ j, Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (n j) / Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (d j) * Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction S.θ ^ (j : ℕ)) :
    F.residuePoint a ∈ IntermediateField.adjoin (S.residueField hPK1) (Set.range W.weightBound) := by
  set A := IntermediateField.adjoin (S.residueField hPK1) (Set.range W.weightBound)
  have hθH : S.θ ∈ S.subgroup := S.intermediate_le_ambient S.generator_mem_intermediate
  set θb : S.residueField hPK1 := Subtype.mk (S.residueBasis S.θ hθH S.valuation_generator_le_one)
    ((S.mem_residueField hPK1 _).2 (residue_mem_subring S.generator_mem_intermediate S.valuation_generator_le_one))
  have hθA : (θb : S.fieldIdeal) ∈ A := A.algebraMap_mem θb
  have heq : F.residuePoint a = ∑ j, S.residueBasis (n j) (W.span_eq_cohomology (hn j)) (hn1 j) *
      (S.residueBasis (d j) (W.span_eq_cohomology (hd j)) (hd1 j).le)⁻¹ * (θb : S.fieldIdeal) ^ (j : ℕ) := by
    apply Subtype.ext
    rw [IntermediateFieldData.coe_sum_of_linearIndependent]
    unfold ReductionData.residuePoint
    rw [IntermediateFieldData.coe_basis, hx]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [IntermediateField.coe_mul, IntermediateField.coe_inv, IntermediateField.coe_pow,
      IntermediateFieldData.coe_basis, div_eq_mul_inv]
    rfl
  rw [heq]
  exact IntermediateField.sum_mem _ fun j _ => A.mul_mem (A.mul_mem (W.residueBasis_mem hPK1 (hn j) (hn1 j))
    (A.inv_mem (W.residueBasis_mem hPK1 (hd j) (hd1 j).le))) (pow_mem hθA _)

end Flag

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements
