import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.FamilyTransportAlongEq
import Desingularization.LogResolution.StableChartRefinement.StabilizingChartCorankInduction
import Desingularization.LogResolution.StableChartRefinement.AffineModelSupAdjoin
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StabilizingChartTheoremCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem isInductionLevel_append_and_isInductionInput [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω)
    {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω}
    (hS : IsInductionLevel κg K₀ T a) (hHasLocalMonomialization : HasLocalMonomialization κg (normValuation Ω) (adjoinTuple K₀ T)) (hc : 0 < corank κg (adjoinTuple K₀ T))
    {M : IntermediateField k Ω} {g : ℝ≥0} {A : Subalgebra k Ω} {Ψ : Finset Ω} (hC : IsInductionInput κg K₀ T a M g A Ψ)
    {u₀ : Ω} {r₀ : ℝ≥0} (hr0 : 0 < r₀) (hr1 : r₀ < 1) (hGu : IsGaussTuple (normValuation Ω) M.val ![u₀] ![r₀])
    (ha' : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ (Fin.append T ![u₀])).val a 1) :
    IsInductionLevel κg K₀ (Fin.append T ![u₀]) a ∧ corank κg (adjoinTuple K₀ (Fin.append T ![u₀])) = corank κg (adjoinTuple K₀ T) ∧
      IsInductionInput κg K₀ (Fin.append T ![u₀]) a (M ⊔ k⟮u₀⟯) g (A ⊔ Algebra.adjoin k {u₀}) Ψ := by
  have hL' : adjoinTuple K₀ (Fin.append T ![u₀]) = adjoinTuple K₀ T ⊔ k⟮u₀⟯ := by rw [← adjoinTuple_adjoinTuple_eq_append, adjoinTuple_singleton]
  have hLM : adjoinTuple K₀ T ≤ M := le_sup_left.trans hC.1
  have hGL : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val ![u₀] ![r₀] := isGaussTuple_of_le hLM hGu
  have hG : IsGaussVariable (normValuation Ω) (adjoinTuple K₀ T) u₀ := Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.isGaussVariable_of_isGaussTuple_of_pos hr0 hGL
  have hEL : IsSmallFiniteTypeOverGround κg (adjoinTuple K₀ T) := hS.2.2.2.1.1
  have htr : Transcendental (adjoinTuple K₀ T) u₀ := Desingularization.LogResolution.LocalUniformizationCharts.GaussExtensionResidues.transcendental_of_isGaussVariable hG
  have hu1 : normValuation Ω u₀ ≤ 1 := by
    have h0 := hGL.1 0
    simp only [Matrix.cons_val_zero] at h0
    rw [h0]
    exact hr1.le
  refine ⟨⟨hS.1, AdjoinedVariable.algebraicIndependent_append_single K₀ hS.2.1 htr, hS.2.2.1, ?_, ?_, hS.2.2.2.2.2.1, ha'⟩, ?_, ?_⟩
  · rw [hL']
    exact AdjoinedVariable.isValuedFunctionFieldOverGround_sup_adjoin hB hS.2.2.2.1 u₀
  · rw [hL']
    exact Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.isFull_sup_adjoin_of_isGaussTuple hEL hS.2.2.2.2.1 hr0 hGL
  · rw [hL']
    exact Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.corank_sup_adjoin_eq_of_isGaussVariable hEL hHasLocalMonomialization hG
  · refine ⟨?_, ?_, hC.2.2.1, ?_, fun ψ hψ => ⟨?_, (hC.2.2.2.2 ψ hψ).2⟩⟩
    · rw [hL']
      refine sup_le (sup_le (hLM.trans le_sup_left) le_sup_right) ?_
      exact (le_sup_right : adjoin k (Set.range a) ≤ adjoinTuple (adjoinTuple K₀ T) a).trans (hC.1.trans le_sup_left)
    · exact hC.2.1.sup_adjoin_simple u₀
    · rw [hL']
      exact AdjoinedVariable.isAffineModel_sup_adjoin hB hC.2.2.2.1 hu1
    · rw [hL']
      exact (le_sup_left : adjoinTuple K₀ T ≤ adjoinTuple K₀ T ⊔ k⟮u₀⟯) (hC.2.2.2.2 ψ hψ).1

end StabilizingChartTheoremCorankSucc
end Desingularization.LogResolution.PushedBall
