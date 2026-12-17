import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ParamAdjunction
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace CastChart
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem range_eq_head_union_range_tail {N : ℕ} (a : Fin (N + 1) → Ω) : Set.range a = {a 0} ∪ Set.range (Fin.tail a) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
  · rintro (h | ⟨j, rfl⟩)
    · exact ⟨0, (Set.mem_singleton_iff.1 h).symm⟩
    · exact ⟨j.succ, rfl⟩

theorem adjoinParams_succ (K : IntermediateField k Ω) {N : ℕ} (a : Fin (N + 1) → Ω) :
    adjoinParams K a = adjoinParams K (Fin.tail a) ⊔ k⟮a 0⟯ := by
  simp only [adjoinParams]
  rw [range_eq_head_union_range_tail, IntermediateField.adjoin_union, sup_comm (adjoin k {a 0}), sup_assoc]

theorem adjoinParams_zero (K : IntermediateField k Ω) (a : Fin 0 → Ω) : adjoinParams K a = K := by
  simp only [adjoinParams, Set.range_eq_empty, IntermediateField.adjoin_empty, sup_bot_eq]

variable [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω]

theorem hasMonomialLocalUniformization_adjoinParams_of_isGaussTuple (hw : ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω)) (hDiv : ValuationCharts.DivisorOfMonomialIsMonomial k Ω (normValuation Ω)) :
    ∀ (N : ℕ) (K : IntermediateField k Ω) (a : Fin N → Ω) (r : Fin N → ℝ≥0), (∀ i, r i ≠ 0) →
      IsGaussTuple (normValuation Ω) K.val a r → Algebra.EssFiniteType k K → HasMonomialLocalUniformization (normValuation Ω) K →
      Algebra.EssFiniteType k (adjoinParams K a) ∧ HasMonomialLocalUniformization (normValuation Ω) (adjoinParams K a) ∧ (IsFull (normValuation Ω) K → IsFull (normValuation Ω) (adjoinParams K a)) := by
  intro N
  induction N with
  | zero =>
    intro K a r _ _ hE hU
    rw [adjoinParams_zero]
    exact ⟨hE, hU, id⟩
  | succ N ih =>
    intro K a r hr hG hE hU
    obtain ⟨h1, h2, h3⟩ :=
      ih K (Fin.tail a) (Fin.tail r) (fun i => hr i.succ) (MonomialChartOfGaussTuple.isGaussTuple_tail hG) hE hU
    have hg : IsGaussVariable (normValuation Ω) (adjoinParams K (Fin.tail a)) (a 0) := MonomialChartOfGaussTuple.isGaussVariable_head_of_ne_zero hG (hr 0)
    have hX := ValuationCharts.GroundFields.localUniformizationGaussExtension_of_isGround hw hDiv (adjoinParams K (Fin.tail a)) (a 0) h1 hg h2
    rw [adjoinParams_succ]
    exact ⟨ValuationCharts.HenselianInvariance.essFiniteType_sup h1 _, hX.1, fun hF => hX.2 (h3 hF)⟩

end CastChart
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
