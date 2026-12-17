import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.FamilyOfEquality
import Desingularization.SemistableReduction.StableCharts.FlowStabilizationInduction
import Desingularization.SemistableReduction.StableCharts.CorankSupAdjoin
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace FlowStabilizationCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem inductionDatumCondition_and_corank_append_of_isGaussTuple [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : LargeField k Ω)
    {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω}
    (hS : InductionDatumCondition K₀ T a) (hHasLocalMonomialization : HasLocalMonomialization (normValuation Ω) (adjoinTuple K₀ T)) (hc : 0 < corank (adjoinTuple K₀ T))
    {M : IntermediateField k Ω} {g : ℝ≥0} {A : Subalgebra k Ω} {Ψ : Finset Ω} (hC : AmbientDataCondition K₀ T a M g A Ψ)
    {u₀ : Ω} {r₀ : ℝ≥0} (hr0 : 0 < r₀) (hr1 : r₀ < 1) (hGu : IsGaussTuple (normValuation Ω) M.val ![u₀] ![r₀])
    (ha' : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ (Fin.append T ![u₀])).val a 1) :
    InductionDatumCondition K₀ (Fin.append T ![u₀]) a ∧ corank (adjoinTuple K₀ (Fin.append T ![u₀])) = corank (adjoinTuple K₀ T) ∧
      AmbientDataCondition K₀ (Fin.append T ![u₀]) a (M ⊔ k⟮u₀⟯) g (A ⊔ Algebra.adjoin k {u₀}) Ψ := by
  have hw := AdjoinCorank.normValuation_algebraMap_eq_one_of_largeField hB
  have hL' : adjoinTuple K₀ (Fin.append T ![u₀]) = adjoinTuple K₀ T ⊔ k⟮u₀⟯ := by rw [← adjoinTuple_adjoinTuple, adjoinTuple_single]
  have hLM : adjoinTuple K₀ T ≤ M := le_sup_left.trans hC.1
  have hGL : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val ![u₀] ![r₀] := MonomialElements.isGaussTuple_of_le hLM hGu
  have hG : IsGaussVariable (normValuation Ω) (adjoinTuple K₀ T) u₀ := GaussVariable.isGaussVariable_of_isGaussTuple hr0 hGL
  have hEL : Algebra.EssFiniteType k (adjoinTuple K₀ T) := hS.2.2.2.1.1
  have htr : Transcendental (adjoinTuple K₀ T) u₀ := (Desingularization.SemistableReduction.Charts.TrivialOnBase.gaussExtensionRatRankResTrdeg_of_isTrivialOnBase hw (adjoinTuple K₀ T) u₀ hEL hG).1
  have hu1 : normValuation Ω u₀ ≤ 1 := by
    have := hGL.1 0
    simp only [Matrix.cons_val_zero] at this
    rw [this]; exact hr1.le
  have hfin := trdeg_finite_of_corank_pos (adjoinTuple K₀ T) hc
  refine ⟨⟨hS.1, AdjoinCorank.algebraicIndependent_append_single K₀ hS.2.1 htr, hS.2.2.1, ?_, ?_, hS.2.2.2.2.2.1, ha'⟩, ?_, ?_⟩
  · rw [hL']; exact AdjoinCorank.isRankOneFunctionFieldValuation_sup_adjoin hB hS.2.2.2.1 u₀
  · rw [hL']
    exact (Desingularization.SemistableReduction.Charts.TrivialOnBase.localMonomializationGaussExtension_of_isTrivialOnBase hw (adjoinTuple K₀ T) u₀ hEL hG hHasLocalMonomialization).2 hS.2.2.2.2.1
  · rw [hL']; exact AdjoinCorank.corank_sup_adjoin_eq hfin htr (AdjoinCorank.rationalRank_add_residueTrdeg_sup_adjoin hB hEL hG)
  · refine ⟨?_, ?_, hC.2.2.1, ?_, fun ψ hψ => ⟨?_, (hC.2.2.2.2 ψ hψ).2⟩⟩
    · rw [hL']
      refine sup_le (sup_le (hLM.trans le_sup_left) le_sup_right) ?_
      exact (le_sup_right : adjoin k (Set.range a) ≤ adjoinTuple (adjoinTuple K₀ T) a).trans (hC.1.trans le_sup_left)
    · exact (Desingularization.SemistableReduction.Charts.TranscendenceDegreeBounds.trdeg_sup_adjoin_le_add_one M u₀).trans_lt (Cardinal.add_lt_aleph0 hC.2.1 Cardinal.one_lt_aleph0)
    · rw [hL']; exact AdjoinCorank.isAffineModel_sup_adjoin hB hC.2.2.2.1 hu1
    · rw [hL']; exact (le_sup_left : adjoinTuple K₀ T ≤ adjoinTuple K₀ T ⊔ k⟮u₀⟯) (hC.2.2.2.2 ψ hψ).1

end FlowStabilizationCorankSucc
end Desingularization.SemistableReduction.FormalFlows
