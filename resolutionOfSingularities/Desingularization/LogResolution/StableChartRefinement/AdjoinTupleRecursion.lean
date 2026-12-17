import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.CastField
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartCast
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem range_eq_singleton_union_range_tail {N : ℕ} (a : Fin (N + 1) → Ω) : Set.range a = {a 0} ∪ Set.range (Fin.tail a) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.cases (Or.inl rfl) (fun i => Or.inr ⟨i, rfl⟩) i
  · rintro (h | ⟨i, rfl⟩)
    · exact ⟨0, (Set.mem_singleton_iff.1 h).symm⟩
    · exact ⟨i.succ, rfl⟩

theorem adjoinTuple_succ (K : IntermediateField k Ω) {N : ℕ} (a : Fin (N + 1) → Ω) :
    adjoinTuple K a = adjoinTuple K (Fin.tail a) ⊔ k⟮a 0⟯ := by
  simp only [adjoinTuple]
  rw [range_eq_singleton_union_range_tail, IntermediateField.adjoin_union, sup_comm (adjoin k {a 0}), sup_assoc]

theorem adjoinTuple_zero (K : IntermediateField k Ω) (a : Fin 0 → Ω) : adjoinTuple K a = K := by
  simp only [adjoinTuple, Set.range_eq_empty, IntermediateField.adjoin_empty, sup_bot_eq]

variable [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω]

theorem isSmallFiniteTypeOverGround_adjoinTuple_of_isGaussTuple (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) :
    ∀ (N : ℕ) (K : IntermediateField k Ω) (a : Fin N → Ω) (r : Fin N → ℝ≥0), (∀ i, r i ≠ 0) →
      IsGaussTuple (normValuation Ω) K.val a r → IsSmallFiniteTypeOverGround κg K → HasLocalMonomialization κg (normValuation Ω) K →
      IsSmallFiniteTypeOverGround κg (adjoinTuple K a) ∧ HasLocalMonomialization κg (normValuation Ω) (adjoinTuple K a) ∧ (IsFull (normValuation Ω) K → IsFull (normValuation Ω) (adjoinTuple K a)) := by
  intro N
  induction N with
  | zero =>
    intro K a r _ _ hE hU
    rw [adjoinTuple_zero]
    exact ⟨hE, hU, id⟩
  | succ N ih =>
    intro K a r hr hG hE hU
    obtain ⟨h1, h2, h3⟩ :=
      ih K (Fin.tail a) (Fin.tail r) (fun i => hr i.succ) (WeightedGaussTupleHead.isGaussTuple_tail hG) hE hU
    have hg : IsGaussVariable (normValuation Ω) (adjoinTuple K (Fin.tail a)) (a 0) := WeightedGaussTupleHead.isGaussVariable_head_of_ne_zero hG (hr 0)
    have hX := LocalUniformizationCharts.TrivialOnGroundField.gaussExtLocalMonomialization_of_isTrivialOn hw κg (adjoinTuple K (Fin.tail a)) (a 0) h1.1 hg h2
    have hwn : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1 := fun c hc => by
      have h' : ‖algebraMap k Ω c‖₊ = 1 := hw c hc
      simpa using congrArg NNReal.toReal h'
    rw [adjoinTuple_succ]
    exact ⟨h1.sup_adjoin hwn (Set.finite_singleton (a 0)), hX.1, fun hF => hX.2 (h3 hF)⟩

end ChartCast
end Desingularization.LogResolution.PushedBall
