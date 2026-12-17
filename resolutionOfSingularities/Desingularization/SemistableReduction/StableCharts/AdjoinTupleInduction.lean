import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.AdjoinTuple
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace ChartCast
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem range_eq_head_union_range_tail {N : ℕ} (a : Fin (N + 1) → Ω) : Set.range a = {a 0} ∪ Set.range (Fin.tail a) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
  · rintro (h | ⟨i, rfl⟩)
    · exact ⟨0, (Set.mem_singleton_iff.1 h).symm⟩
    · exact ⟨i.succ, rfl⟩

theorem adjoinTuple_succ (K : IntermediateField k Ω) {N : ℕ} (a : Fin (N + 1) → Ω) :
    adjoinTuple K a = adjoinTuple K (Fin.tail a) ⊔ k⟮a 0⟯ := by
  simp only [adjoinTuple]
  rw [range_eq_head_union_range_tail, IntermediateField.adjoin_union, sup_comm (adjoin k {a 0}), sup_assoc]

theorem adjoinTuple_zero (K : IntermediateField k Ω) (a : Fin 0 → Ω) : adjoinTuple K a = K := by
  simp only [adjoinTuple, Set.range_eq_empty, IntermediateField.adjoin_empty, sup_bot_eq]

variable [Desingularization.PerfectBaseField k] [IsAlgClosed Ω]

theorem hasLocalMonomialization_adjoinTuple_of_isGaussTuple (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) :
    ∀ (N : ℕ) (K : IntermediateField k Ω) (a : Fin N → Ω) (r : Fin N → ℝ≥0), (∀ i, r i ≠ 0) →
      IsGaussTuple (normValuation Ω) K.val a r → Algebra.EssFiniteType k K → HasLocalMonomialization (normValuation Ω) K →
      Algebra.EssFiniteType k (adjoinTuple K a) ∧ HasLocalMonomialization (normValuation Ω) (adjoinTuple K a) ∧ (IsFullValuation (normValuation Ω) K → IsFullValuation (normValuation Ω) (adjoinTuple K a)) := by
  intro N
  induction N with
  | zero =>
    intro K a r _ _ hE hU
    rw [adjoinTuple_zero]
    exact ⟨hE, hU, id⟩
  | succ N ih =>
    intro K a r hr hG hE hU
    obtain ⟨h1, h2, h3⟩ :=
      ih K (Fin.tail a) (Fin.tail r) (fun i => hr i.succ) (MonomialChartAdjoinGauss.isGaussTuple_tail hG) hE hU
    have hg : IsGaussVariable (normValuation Ω) (adjoinTuple K (Fin.tail a)) (a 0) := MonomialChartAdjoinGauss.isGaussVariable_head_of_ne_zero hG (hr 0)
    have hX := Charts.TrivialOnBase.localMonomializationGaussExtension_of_isTrivialOnBase hw (adjoinTuple K (Fin.tail a)) (a 0) h1 hg h2
    rw [adjoinTuple_succ]
    exact ⟨Charts.HenselizationInvariance.essFiniteType_sup_adjoin h1 _, hX.1, fun hF => hX.2 (h3 hF)⟩

end ChartCast
end Desingularization.SemistableReduction.FormalFlows
