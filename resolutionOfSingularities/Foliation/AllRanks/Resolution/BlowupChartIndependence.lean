import Foliation.AllRanks.Resolution.BlowupFieldModule

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Foliation.AllRanks.Resolution

open Polynomial Resolution

section

variable {M : Type u} [CommRing M] {r : ℕ}

lemma m1_eq_adjoin_radical_weightedTransforms (ci : BlowupChartData M r) (hw : 1 ≤ ci.denominator) :
    ci.chartRing = Algebra.adjoin M ({ci.radical} ∪ ci.weightedTransforms) := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    apply Set.union_subset
    · exact Set.Subset.trans (Set.subset_union_left) Algebra.subset_adjoin
    · rintro _ ⟨q, hq, rfl⟩
      apply Algebra.subset_adjoin
      apply Set.mem_union_right
      obtain ⟨g, n⟩ := q
      refine ⟨(n : ℤ), g, ?_, rfl⟩
      have hp : ((g, (n : ℚ) / ci.denominator) : M × ℚ) ∈ ci.reesGens := ⟨g, n, hq, rfl⟩
      have := fst_mem_rees_of_mem_gens ci.reesGens hp le_rfl
      rw [Int.cast_natCast]
      exact this
  · apply Algebra.adjoin_le
    apply Set.union_subset
    · rw [Set.singleton_subset_iff]; exact ci.radical_mem_chartRing
    · rintro _ ⟨n, f, hf, rfl⟩
      exact BlowupChartRing.ι_mul_radicalZpow_neg_mem_of_mem_Jr ci hw hf

end

open Resolution in
theorem m1_eq_adjoin_and_chartRing_chartFields_independent_of_contacts : AnyUniverse.BlowupChartIndependentOfChoices.{u} := by
  intro M _ Δ r hr ci v hH
  subst hr
  refine ⟨m1_eq_adjoin_radical_weightedTransforms ci (hyp_one_le_weight hH), ?_⟩
  intro x' Y' β' SJ' hH' hJ
  set ci' : BlowupChartData M Δ.rank := {ci with contact := x', transversalField := Y', β := β', idealGens := SJ'} with hci'
  have hJf : ci'.reesIdeal = ci.reesIdeal := _root_.funext hJ
  have ht : ci'.weightedTransforms = ci.weightedTransforms := by
    unfold BlowupChartData.weightedTransforms
    simp only [hJ]
    try rfl
  have hM : (SetLike.coe ci'.chartRing : Set ci.AdjoinRadicalAway) = ci.chartRing := by
    rw [m1_eq_adjoin_radical_weightedTransforms ci' (hyp_one_le_weight hH'), m1_eq_adjoin_radical_weightedTransforms ci (hyp_one_le_weight hH), ht]
    rfl
  have hM' : ∀ a : ci.AdjoinRadicalAway, a ∈ ci'.chartRing ↔ a ∈ ci.chartRing := by
    intro a
    rw [← SetLike.mem_coe, hM, SetLike.mem_coe]
  refine ⟨hM, ?_⟩
  apply Set.Subset.antisymm
  · intro η hη
    change η ∈ ci'.chartFields at hη
    induction hη using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      rw [chartBasis_eq_kummerRootPowSmulField ci' j]
      have h := hasDegree_blowupBasisField hH' j
      rw [hJf] at h
      exact kummerRootPowSmulField_mem_chartFields_of_hasDegree hH _ _ h
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul a x _ hx =>
      rw [smul_chartRing_eq_coe_smul]
      have := Submodule.smul_mem ci.chartFields (⟨a.1, (hM' a.1).mp a.2⟩ : ci.chartRing) hx
      rw [smul_chartRing_eq_coe_smul] at this
      exact this
  · intro η hη
    change η ∈ ci.chartFields at hη
    change η ∈ ci'.chartFields
    induction hη using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      rw [chartBasis_eq_kummerRootPowSmulField ci j]
      have h := hasDegree_blowupBasisField hH j
      rw [← hJf] at h
      exact kummerRootPowSmulField_mem_chartFields_of_hasDegree hH' _ _ h
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul a x _ hx =>
      rw [smul_chartRing_eq_coe_smul]
      have := Submodule.smul_mem ci'.chartFields (⟨a.1, (hM' a.1).mpr a.2⟩ : ci'.chartRing) hx
      rw [smul_chartRing_eq_coe_smul] at this
      exact this

end Foliation.AllRanks.Resolution
