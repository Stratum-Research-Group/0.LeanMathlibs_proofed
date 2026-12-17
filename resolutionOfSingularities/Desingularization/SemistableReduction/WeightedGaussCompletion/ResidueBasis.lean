import Desingularization.SemistableReduction.WeightedGaussCompletion.OrthonormalFlagBasis
import Desingularization.SemistableReduction.AdditivePolynomials.NormValuationSubring
open Polynomial Filter Topology
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

namespace OrthonormalFlagBasis
variable {S : SimpleRootSetup K} {N : ℕ} (W : OrthonormalFlagBasis S N)

noncomputable def residueBasis (i : Fin N) : S.residueIntermediateField := S.residueOf (W.w i) (W.basis_mem i) (W.norm_basis_le_one i)

theorem residueAlgEquiv_residueBasis_sub_mem_span_lower {σ : S.compositumClosureAdjoinRoot ≃+* S.compositumClosureAdjoinRoot} (hσ : IsImageFixingIsometry S σ) (i : Fin N) :
    S.residueAlgEquiv σ hσ (W.residueBasis i) - W.residueBasis i ∈ Submodule.span S.perfectResidueField (W.residueBasis '' {i' | i' < i}) := by
  classical
  obtain ⟨e, he, he1, d, hd1, hδ⟩ := W.exists_map_basis_sub_eq_sum_lower_add_small (σ := σ) hσ i
  set eb : Fin N → S.perfectResidueField := fun k => ⟨residue (e k : K), residue_mem_residueSubfield (e k).2 (he1 k)⟩
  have hterm : ∀ k, ‖(e k : K) * W.w k‖ ≤ 1 := fun k => by
    rw [norm_mul]; exact mul_le_one₀ (he1 k) (norm_nonneg _) (W.norm_basis_le_one k)
  have heq : S.residueAlgEquiv σ hσ (W.residueBasis i) - W.residueBasis i = ∑ k, eb k • W.residueBasis k := by
    apply Subtype.ext
    have h1 : ‖(σ ⟨W.w i, W.basis_mem i⟩ : K)‖ ≤ 1 := by rw [hσ.iso]; exact W.norm_basis_le_one i
    have hs1 : ‖∑ k, (e k : K) * W.w k‖ ≤ 1 :=
      norm_sum_le_of_norm_le _ _ zero_le_one fun k _ => hterm k
    have hd1' : ‖d * W.w i‖ ≤ 1 := by rw [norm_mul, W.norm1, mul_one]; exact hd1.le
    have hres0 : residue (d * W.w i) = 0 :=
      (residue_eq_zero_iff hd1').2 (by rw [norm_mul, W.norm1, mul_one]; exact hd1)
    have hL : ((S.residueAlgEquiv σ hσ (W.residueBasis i) - W.residueBasis i : S.residueIntermediateField) : Desingularization.NonarchimedeanAnalysis.NormResidueField K) =
        residue (σ ⟨W.w i, W.basis_mem i⟩ : K) - residue (W.w i) := by
      rw [AddSubgroupClass.coe_sub]; unfold residueBasis; rw [SimpleRootSetup.residueAlgEquiv_residueOf, SimpleRootSetup.coe_residueOf]
    rw [hL, ← residue_sub h1 (W.norm_basis_le_one i), hδ, residue_add hs1 hd1', hres0, add_zero,
      residue_sum _ _ fun k _ => hterm k, SimpleRootSetup.coe_sum_residueIntermediateField]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [SimpleRootSetup.coe_smul_residueIntermediateField, residue_mul (he1 k) (W.norm_basis_le_one k)]; rfl
  rw [heq]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases hk : k < i
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
  · have : eb k = 0 := Subtype.ext (by simp only [eb, he k hk, ZeroMemClass.coe_zero, residue_zero])
    rw [this, zero_smul]; exact Submodule.zero_mem _

end OrthonormalFlagBasis

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
