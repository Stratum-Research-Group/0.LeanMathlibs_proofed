import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.AdjoinElement
open Polynomial Filter Topology
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

namespace Flag
variable {S : IntermediateFieldData K} {N : ℕ} (W : Flag S N)

theorem residue_finite (hfin : ∀ i, {r : residue K | ∃ σ ∈ galoisSubgroup S, r = Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (σ ⟨W.w i, W.w_mem i⟩ : K)}.Finite)
    {y : K} (hy : y ∈ Submodule.span S.P (Set.range W.w)) (hy1 : ‖y‖ ≤ 1) :
    {r : residue K | ∃ σ ∈ galoisSubgroup S, r = Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (σ ⟨y, W.span_eq_cohomology hy⟩ : K)}.Finite := by
  classical
  obtain ⟨e, -, hye⟩ := W.span_representatives Set.univ (by rwa [Set.image_univ])
  have he1 : ∀ k, ‖(e k : K)‖ ≤ 1 := fun k => by
    have := W.orth e k
    rw [← hye] at this
    exact this.trans hy1
  set T := Set.pi Set.univ fun k => {r : residue K | ∃ σ ∈ galoisSubgroup S, r = Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (σ ⟨W.w k, W.w_mem k⟩ : K)}
  have hT : T.Finite := Set.Finite.pi fun k => hfin k
  refine (hT.image fun t => ∑ k, Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (e k : K) * t k).subset ?_
  rintro _ ⟨σ, hσ, rfl⟩
  have hσ' : GaloisData S σ := hσ
  refine ⟨fun k => Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (σ ⟨W.w k, W.w_mem k⟩ : K), fun k _ => ⟨σ, hσ, rfl⟩, ?_⟩
  have hyH : (⟨y, W.span_eq_cohomology hy⟩ : S.subgroup) = ∑ k, (⟨(e k : K), S.p_le_subgroup (e k).2⟩ : S.subgroup) *
      ⟨W.w k, W.w_mem k⟩ := Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; simp [hye])
  have hres : ∀ k, Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (σ ⟨(e k : K), S.p_le_subgroup (e k).2⟩ : K) = Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (e k : K) := fun k => by
    by_cases h0 : (e k : K) = 0
    · have : (⟨(e k : K), S.p_le_subgroup (e k).2⟩ : S.subgroup) = 0 := Subtype.ext (by
        show (e k : K) = ((0 : S.subgroup) : K)
        rw [h0]
        simp)
      rw [this, map_zero, h0]
      simp
    · have hne : (⟨(e k : K), S.p_le_subgroup (e k).2⟩ : S.subgroup) ≠ 0 := fun h => h0 (by
        have := congrArg Subtype.val h
        simpa using this)
      exact (residue_eq_residue_iff (by rw [hσ'.iso]; exact he1 k) (he1 k)).2
        (lt_of_lt_of_le (hσ'.pfix _ (e k).2 hne) (he1 k))
  simp only
  rw [hyH, map_sum, AddSubmonoidClass.coe_finsetSum,
    residue_sum _ _ fun k _ => by
      rw [map_mul, Subfield.coe_mul, norm_mul, hσ'.iso, hσ'.iso]
      exact mul_le_one₀ (he1 k) (norm_nonneg _) (W.w_one k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, Subfield.coe_mul, residue_mul (by rw [hσ'.iso]; exact he1 k) (by rw [hσ'.iso]; exact W.w_one k),
    hres]

end Flag

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements
