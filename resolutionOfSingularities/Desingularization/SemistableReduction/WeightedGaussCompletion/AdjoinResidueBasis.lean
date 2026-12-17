import Desingularization.SemistableReduction.WeightedGaussCompletion.ResidueMatrixStabilizesSpan
import Desingularization.SemistableReduction.WeightedGaussCompletion.ResidueFrameVectorExpansion
import Desingularization.SemistableReduction.WeightedGaussCompletion.ExistenceOfOrthonormalFlagBasis
open Polynomial Filter Topology
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

namespace OrthonormalFlagBasis
variable {S : SimpleRootSetup K} {N : ℕ} (W : OrthonormalFlagBasis S N)

theorem mem_compositumClosureAdjoinRoot_of_mem_span {v : K} (hv : v ∈ Submodule.span S.P (Set.range W.w)) : v ∈ S.compositumClosureAdjoinRoot := by
  obtain ⟨e, -, rfl⟩ := W.exists_sum_of_mem_span_image Set.univ (by rwa [Set.image_univ])
  exact Subfield.sum_mem _ fun k _ => Subfield.mul_mem _ (S.perfectSubfield_le_compositumClosureAdjoinRoot (e k).2) (W.basis_mem k)

theorem residueOf_mem_adjoin_residueBasis (hPK1 : S.P ≤ S.baseClosureAdjoinRoot) {v : K} (hv : v ∈ Submodule.span S.P (Set.range W.w)) (hv1 : ‖v‖ ≤ 1) :
    S.residueOf v (W.mem_compositumClosureAdjoinRoot_of_mem_span hv) hv1 ∈ IntermediateField.adjoin (S.intermediateResidueField hPK1) (Set.range W.residueBasis) := by
  obtain ⟨e, -, hve⟩ := W.exists_sum_of_mem_span_image Set.univ (by rwa [Set.image_univ])
  have he1 : ∀ k, ‖(e k : K)‖ ≤ 1 := fun k => by
    have := W.orth e k
    rw [← hve] at this
    exact this.trans hv1
  have hek : ∀ k, residue (e k : K) ∈ residueSubfield S.baseClosureAdjoinRoot := fun k => residue_mem_residueSubfield (hPK1 (e k).2) (he1 k)
  set c : Fin N → S.intermediateResidueField hPK1 := fun k => Subtype.mk (S.residueOf (e k : K) (S.perfectSubfield_le_compositumClosureAdjoinRoot (e k).2) (he1 k))
    ((S.mem_intermediateResidueField hPK1 _).2 (hek k))
  have heq : S.residueOf v (W.mem_compositumClosureAdjoinRoot_of_mem_span hv) hv1 = ∑ k, c k • W.residueBasis k := by
    apply Subtype.ext
    rw [SimpleRootSetup.coe_sum_residueIntermediateField, SimpleRootSetup.coe_residueOf]
    conv_lhs => rw [hve]
    rw [residue_sum _ _ fun k _ => by rw [norm_mul]; exact mul_le_one₀ (he1 k) (norm_nonneg _) (W.norm_basis_le_one k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [SimpleRootSetup.coe_smul_intermediateResidueField, residue_mul (he1 k) (W.norm_basis_le_one k)]
    rfl
  rw [heq]
  exact IntermediateField.sum_mem _ fun k _ => IntermediateField.smul_mem _
    (IntermediateField.subset_adjoin _ _ (Set.mem_range_self k))

end OrthonormalFlagBasis

namespace OrthonormalFlagBasis
variable {S : SimpleRootSetup K} {N : ℕ} (W : OrthonormalFlagBasis S N)

theorem residueFrameVector_mem_adjoin_residueBasis (hPK1 : S.P ≤ S.baseClosureAdjoinRoot) (F : OrthogonalFrame S) (a : Fin F.m) {D : ℕ} (n d : Fin D → K)
    (hn : ∀ j, n j ∈ Submodule.span S.P (Set.range W.w))
    (hd : ∀ j, d j ∈ Submodule.span S.P (Set.range W.w)) (hn1 : ∀ j, ‖n j‖ ≤ 1) (hd1 : ∀ j, ‖d j‖ = 1)
    (hx : residue (F.frameVector a) = ∑ j, residue (n j) / residue (d j) * residue S.θ ^ (j : ℕ)) :
    F.residueFrameVector a ∈ IntermediateField.adjoin (S.intermediateResidueField hPK1) (Set.range W.residueBasis) := by
  set A := IntermediateField.adjoin (S.intermediateResidueField hPK1) (Set.range W.residueBasis)
  have hθH : S.θ ∈ S.compositumClosureAdjoinRoot := S.baseClosureAdjoinRoot_le_compositumClosureAdjoinRoot S.root_mem_baseClosureAdjoinRoot
  set θb : S.intermediateResidueField hPK1 := Subtype.mk (S.residueOf S.θ hθH S.norm_root_le_one)
    ((S.mem_intermediateResidueField hPK1 _).2 (residue_mem_residueSubfield S.root_mem_baseClosureAdjoinRoot S.norm_root_le_one))
  have hθA : (θb : S.residueIntermediateField) ∈ A := A.algebraMap_mem θb
  have heq : F.residueFrameVector a = ∑ j, S.residueOf (n j) (W.mem_compositumClosureAdjoinRoot_of_mem_span (hn j)) (hn1 j) *
      (S.residueOf (d j) (W.mem_compositumClosureAdjoinRoot_of_mem_span (hd j)) (hd1 j).le)⁻¹ * (θb : S.residueIntermediateField) ^ (j : ℕ) := by
    apply Subtype.ext
    rw [SimpleRootSetup.coe_sum_residueIntermediateField]
    unfold OrthogonalFrame.residueFrameVector
    rw [SimpleRootSetup.coe_residueOf, hx]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [IntermediateField.coe_mul, IntermediateField.coe_inv, IntermediateField.coe_pow,
      SimpleRootSetup.coe_residueOf, div_eq_mul_inv]
    rfl
  rw [heq]
  exact IntermediateField.sum_mem _ fun j _ => A.mul_mem (A.mul_mem (W.residueOf_mem_adjoin_residueBasis hPK1 (hn j) (hn1 j))
    (A.inv_mem (W.residueOf_mem_adjoin_residueBasis hPK1 (hd j) (hd1 j).le))) (pow_mem hθA _)

end OrthonormalFlagBasis

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
