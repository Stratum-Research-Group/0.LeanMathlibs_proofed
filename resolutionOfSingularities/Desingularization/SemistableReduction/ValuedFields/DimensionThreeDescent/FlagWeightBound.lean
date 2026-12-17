import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.WeightedFlag
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.ExtensionIntegers
open Polynomial Filter Topology
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

namespace Flag
variable {S : IntermediateFieldData K} {N : ℕ} (W : Flag S N)

noncomputable def weightBound (i : Fin N) : S.fieldIdeal := S.residueBasis (W.w i) (W.w_mem i) (W.w_one i)

theorem w_condition_residue {σ : S.subgroup ≃+* S.subgroup} (hσ : GaloisData S σ) (i : Fin N) :
    S.residueAlgebra σ hσ (W.weightBound i) - W.weightBound i ∈ Submodule.span S.residueMap (W.weightBound '' {i' | i' < i}) := by
  classical
  obtain ⟨e, he, he1, d, hd1, hδ⟩ := W.w_condition (σ := σ) hσ i
  set eb : Fin N → S.residueMap := fun k => ⟨Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (e k : K), residue_mem_subring (e k).2 (he1 k)⟩
  have hterm : ∀ k, ‖(e k : K) * W.w k‖ ≤ 1 := fun k => by
    rw [norm_mul]; exact mul_le_one₀ (he1 k) (norm_nonneg _) (W.w_one k)
  have heq : S.residueAlgebra σ hσ (W.weightBound i) - W.weightBound i = ∑ k, eb k • W.weightBound k := by
    apply Subtype.ext
    have h1 : ‖(σ ⟨W.w i, W.w_mem i⟩ : K)‖ ≤ 1 := by rw [hσ.iso]; exact W.w_one i
    have hs1 : ‖∑ k, (e k : K) * W.w k‖ ≤ 1 :=
      Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.norm_sum_le _ _ zero_le_one fun k _ => hterm k
    have hd1' : ‖d * W.w i‖ ≤ 1 := by rw [norm_mul, W.norm1, mul_one]; exact hd1.le
    have hres0 : Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (d * W.w i) = 0 :=
      (residue_eq_zero_iff hd1').2 (by rw [norm_mul, W.norm1, mul_one]; exact hd1)
    have hL : ((S.residueAlgebra σ hσ (W.weightBound i) - W.weightBound i : S.fieldIdeal) : residue K) =
        Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (σ ⟨W.w i, W.w_mem i⟩ : K) - Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (W.w i) := by
      rw [AddSubgroupClass.coe_sub]; unfold weightBound; rw [IntermediateFieldData.residue_basis, IntermediateFieldData.coe_basis]
    rw [hL, ← residue_sub h1 (W.w_one i), hδ, residue_add hs1 hd1', hres0, add_zero,
      residue_sum _ _ fun k _ => hterm k, IntermediateFieldData.coe_sum_of_linearIndependent]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [IntermediateFieldData.coe_smul_of_linearIndependent, residue_mul (he1 k) (W.w_one k)]; rfl
  rw [heq]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases hk : k < i
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
  · have h0 : eb k = 0 :=
      Subtype.ext (by simp only [eb, he k hk, ZeroMemClass.coe_zero, residue_zero])
    rw [h0, zero_smul]
    exact Submodule.zero_mem _

end Flag

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements
