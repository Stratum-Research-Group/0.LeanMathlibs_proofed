import Desingularization.SemistableReduction.WeightedGaussCompletion.AdjoinFrameVector
open Polynomial Filter Topology
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

namespace OrthonormalFlagBasis
variable {S : SimpleRootSetup K} {N : ℕ} (W : OrthonormalFlagBasis S N)

theorem finite_residue_image_of_mem_span (hfin : ∀ i, {r : Desingularization.NonarchimedeanAnalysis.NormResidueField K | ∃ σ ∈ imageFixingIsometrySubgroup S, r = residue (σ ⟨W.w i, W.basis_mem i⟩ : K)}.Finite)
    {y : K} (hy : y ∈ Submodule.span S.P (Set.range W.w)) (hy1 : ‖y‖ ≤ 1) :
    {r : Desingularization.NonarchimedeanAnalysis.NormResidueField K | ∃ σ ∈ imageFixingIsometrySubgroup S, r = residue (σ ⟨y, W.mem_compositumClosureAdjoinRoot_of_mem_span hy⟩ : K)}.Finite := by
  classical
  obtain ⟨e, -, hye⟩ := W.exists_sum_of_mem_span_image Set.univ (by rwa [Set.image_univ])
  have he1 : ∀ k, ‖(e k : K)‖ ≤ 1 := fun k => by
    have := W.orth e k; rw [← hye] at this; exact this.trans hy1
  set T := Set.pi Set.univ fun k => {r : Desingularization.NonarchimedeanAnalysis.NormResidueField K | ∃ σ ∈ imageFixingIsometrySubgroup S, r = residue (σ ⟨W.w k, W.basis_mem k⟩ : K)}
  have hT : T.Finite := Set.Finite.pi fun k => hfin k
  refine (hT.image fun t => ∑ k, residue (e k : K) * t k).subset ?_
  rintro _ ⟨σ, hσ, rfl⟩
  have hσ' : IsImageFixingIsometry S σ := hσ
  refine ⟨fun k => residue (σ ⟨W.w k, W.basis_mem k⟩ : K), fun k _ => ⟨σ, hσ, rfl⟩, ?_⟩
  have hyH : (⟨y, W.mem_compositumClosureAdjoinRoot_of_mem_span hy⟩ : S.compositumClosureAdjoinRoot) = ∑ k, (⟨(e k : K), S.perfectSubfield_le_compositumClosureAdjoinRoot (e k).2⟩ : S.compositumClosureAdjoinRoot) *
      ⟨W.w k, W.basis_mem k⟩ := Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; simp [hye])
  have hres : ∀ k, residue (σ ⟨(e k : K), S.perfectSubfield_le_compositumClosureAdjoinRoot (e k).2⟩ : K) = residue (e k : K) := fun k => by
    by_cases h0 : (e k : K) = 0
    · have : (⟨(e k : K), S.perfectSubfield_le_compositumClosureAdjoinRoot (e k).2⟩ : S.compositumClosureAdjoinRoot) = 0 := Subtype.ext (by
        show (e k : K) = ((0 : S.compositumClosureAdjoinRoot) : K); rw [h0]; simp)
      rw [this, map_zero, h0]; simp
    · have hne : (⟨(e k : K), S.perfectSubfield_le_compositumClosureAdjoinRoot (e k).2⟩ : S.compositumClosureAdjoinRoot) ≠ 0 := fun h => h0 (by
        have := congrArg Subtype.val h; simpa using this)
      exact (residue_eq_residue_iff (by rw [hσ'.iso]; exact he1 k) (he1 k)).2
        (lt_of_lt_of_le (hσ'.pfix _ (e k).2 hne) (he1 k))
  simp only
  rw [hyH, map_sum, AddSubmonoidClass.coe_finsetSum,
    residue_sum _ _ fun k _ => by
      rw [map_mul, Subfield.coe_mul, norm_mul, hσ'.iso, hσ'.iso]
      exact mul_le_one₀ (he1 k) (norm_nonneg _) (W.norm_basis_le_one k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, Subfield.coe_mul, residue_mul (by rw [hσ'.iso]; exact he1 k) (by rw [hσ'.iso]; exact W.norm_basis_le_one k),
    hres]

end OrthonormalFlagBasis

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
