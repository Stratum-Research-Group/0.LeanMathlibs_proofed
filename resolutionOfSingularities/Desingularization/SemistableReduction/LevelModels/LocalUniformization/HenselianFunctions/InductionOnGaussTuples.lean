import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FamilyCast
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CorankInduction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussVariableInvariants
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace StabilizingGaussExtensionCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem inductionHypotheses_append_of_isGaussTuple [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeExtension k Ω) (hDiv : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial k Ω (normValuation Ω))
    {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω}
    (hS : InductionDatumHypotheses K₀ T a) (hMonomialLocalUniformization : HasMonomialLocalUniformization (normValuation Ω) (adjoinParams K₀ T)) (hc : 0 < corank (adjoinParams K₀ T))
    {M : IntermediateField k Ω} {g : ℝ≥0} {A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {Ψ : Finset Ω} (hC : InductionCallHypotheses K₀ T a M g A Ψ)
    {u₀ : Ω} {r₀ : ℝ≥0} (hr0 : 0 < r₀) (hr1 : r₀ < 1) (hGu : IsGaussTuple (normValuation Ω) M.val ![u₀] ![r₀])
    (ha' : IsGaussTuple (normValuation Ω) (adjoinParams K₀ (Fin.append T ![u₀])).val a 1) :
    InductionDatumHypotheses K₀ (Fin.append T ![u₀]) a ∧ corank (adjoinParams K₀ (Fin.append T ![u₀])) = corank (adjoinParams K₀ T) ∧
      InductionCallHypotheses K₀ (Fin.append T ![u₀]) a (M ⊔ k⟮u₀⟯) g (A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) {u₀}) Ψ := by
  have hw := AdjoinTranscendental.isGround_of_isLargeExtension hB
  have hL' : adjoinParams K₀ (Fin.append T ![u₀]) = adjoinParams K₀ T ⊔ k⟮u₀⟯ := by rw [← adjoinParams_adjoinParams, adjoinParams_singleton]
  have hLM : adjoinParams K₀ T ≤ M := le_sup_left.trans hC.1
  have hGL : IsGaussTuple (normValuation Ω) (adjoinParams K₀ T).val ![u₀] ![r₀] := MonomialElements.isGaussTuple_of_le hLM hGu
  have hG : IsGaussVariable (normValuation Ω) (adjoinParams K₀ T) u₀ := GaussVariableOfTuple.isGaussVariable_of_isGaussTuple hr0 hGL
  have hEL : Algebra.EssFiniteType k (adjoinParams K₀ T) := hS.2.2.2.1.1
  have htr : Transcendental (adjoinParams K₀ T) u₀ := (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.ratRankResTrdegOfGaussExtension_of_isGround hw (adjoinParams K₀ T) u₀ hEL hG).1
  have hu1 : normValuation Ω u₀ ≤ 1 := by
    have := hGL.1 0
    simp only [Matrix.cons_val_zero] at this
    rw [this]; exact hr1.le
  have hfin := trdeg_finite_of_corank_pos (adjoinParams K₀ T) hc
  refine ⟨⟨hS.1, AdjoinTranscendental.algebraicIndependent_append_of_transcendental K₀ hS.2.1 htr, hS.2.2.1, ?_, ?_, hS.2.2.2.2.2.1, ha'⟩, ?_, ?_⟩
  · rw [hL']; exact AdjoinTranscendental.isRankOneValuedFunctionField_sup_adjoin hB hS.2.2.2.1 u₀
  · rw [hL']
    exact (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.localUniformizationGaussExtension_of_isGround hw hDiv (adjoinParams K₀ T) u₀ hEL hG hMonomialLocalUniformization).2 hS.2.2.2.2.1
  · rw [hL']; exact AdjoinTranscendental.corank_sup_adjoin_eq_of_transcendental hfin htr (AdjoinTranscendental.rationalRank_add_residueTrdeg_sup_of_isGaussVariable hB hEL hG)
  · refine ⟨?_, ?_, hC.2.2.1, ?_, fun ψ hψ => ⟨?_, (hC.2.2.2.2 ψ hψ).2⟩⟩
    · rw [hL']
      refine sup_le (sup_le (hLM.trans le_sup_left) le_sup_right) ?_
      exact (le_sup_right : adjoin k (Set.range a) ≤ adjoinParams (adjoinParams K₀ T) a).trans (hC.1.trans le_sup_left)
    · exact (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.RankTranscendenceBounds.trdeg_sup_adjoin_le M u₀).trans_lt (Cardinal.add_lt_aleph0 hC.2.1 Cardinal.one_lt_aleph0)
    · rw [hL']; exact AdjoinTranscendental.isAffineModel_sup_adjoin_of_le_one hB hC.2.2.2.1 hu1
    · rw [hL']; exact (le_sup_left : adjoinParams K₀ T ≤ adjoinParams K₀ T ⊔ k⟮u₀⟯) (hC.2.2.2.2 ψ hψ).1

end StabilizingGaussExtensionCorankSucc
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
