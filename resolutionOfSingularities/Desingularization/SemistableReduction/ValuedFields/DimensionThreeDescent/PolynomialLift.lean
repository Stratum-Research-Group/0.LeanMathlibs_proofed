import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.SeparableResidueField
open Polynomial Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.UnramifiedExtension

variable {Kb : Type u} [NormedField Kb] [IsUltrametricDist Kb]

theorem eval_sub_mem_valuationRing {K1 : Subfield Kb} (gO : (valuationSubring K1)[X]) (t : valuationSubring K1) :
    (gO.map (valuationSubring K1).subtype).eval (t : Kb) = (gO.eval t).1 := by
  rw [eval_map]
  exact Polynomial.eval₂_at_apply (valuationSubring K1).subtype t

theorem residue_eval {K1 : Subfield Kb} (gO : (valuationSubring K1)[X]) (t : valuationSubring K1) :
    residue K1 (gO.eval t) = (gO.map (residue K1)).eval (residue K1 t) := by
  rw [eval_map]
  exact (Polynomial.eval₂_at_apply (residue K1) t).symm

theorem exists_lift_polynomial {Kc K1 L : Subfield Kb} (h : Kc ≤ K1) (hLc : L ≤ Kc)
    (hdense : ∀ x ∈ Kc, ∀ ε : ℝ, 0 < ε → ∃ y ∈ L, ‖x - y‖ < ε)
    (μ : (completionResidueField Kc K1 h)[X]) (hμ : μ.Monic) :
    ∃ gO : (valuationSubring K1)[X], gO.Monic ∧ (∀ i, ((gO.coeff i : valuationSubring K1) : Kb) ∈ L) ∧
      gO.map (residue K1) = μ.map (completionResidueField Kc K1 h).subtype := by
  set d := μ.natDegree
  have hl : ∀ i : Fin d, ∃ y : valuationSubring K1, (y : Kb) ∈ L ∧ residue K1 y = (μ.coeff i : residueField K1) := by
    intro i
    obtain ⟨x, hxK, hxr⟩ := (μ.coeff i).2
    obtain ⟨y, hyL, hxy⟩ := hdense _ hxK 1 one_pos
    have hy1 : ‖y‖ ≤ 1 := by
      have e : y = (x : Kb) + -((x : Kb) - y) := by ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (mem_valuationRing_extension.1 x.2).2 ?_)
      rw [norm_neg]
      exact hxy.le
    refine ⟨⟨y, mem_valuationRing_extension.2 ⟨h (hLc hyL), hy1⟩⟩, hyL, ?_⟩
    rw [← hxr, residue_eq]
    show ‖y - (x : Kb)‖ < 1
    rw [← norm_neg, neg_sub]
    exact hxy
  choose y hyL hyr using hl
  refine ⟨X ^ d + ∑ i : Fin d, C (y i) * X ^ (i : ℕ), monic_X_pow_add (degree_sum_fin_lt _), ?_, ?_⟩
  · intro k
    rw [coeff_add, finsetSum_coeff]
    push_cast
    refine L.add_mem ?_ (L.sum_mem fun i _ => ?_)
    · rw [coeff_X_pow]
      split_ifs <;> simp [L.one_mem, L.zero_mem]
    · rw [coeff_C_mul_X_pow]
      split_ifs
      · exact hyL i
      · simp [L.zero_mem]
  · rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
    conv_rhs => rw [hμ.as_sum]
    rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Finset.sum_range]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.map_mul, Polynomial.map_mul, map_C, map_C, Polynomial.map_pow, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_X, hyr i]
    rfl

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.UnramifiedExtension
