import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GaussExtensionProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ValuationResidueField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.NewtonIteration
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

namespace RankTranscendenceBounds
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem trdeg_sup_adjoin_of_isIntegral {l : IntermediateField k Ω} {T : Ω} (hint : IsIntegral l T) :
    Algebra.trdeg k (l ⊔ k⟮T⟯ : IntermediateField k Ω) = Algebra.trdeg k l := by
  have e : (l⟮T⟯.restrictScalars k) = l ⊔ k⟮T⟯ := restrictScalars_adjoin_eq_sup (K := l) (S := {T})
  have := isAlgebraic_adjoin_simple hint
  have : FaithfulSMul l l⟮T⟯ :=
    (faithfulSMul_iff_algebraMap_injective l l⟮T⟯).mpr (algebraMap l l⟮T⟯).injective
  have : FaithfulSMul k l := (faithfulSMul_iff_algebraMap_injective k l).mpr (algebraMap k l).injective
  have h1 := trdeg_add_eq (A := l⟮T⟯) k l
  rw [trdeg_eq_zero (R := l) (A := l⟮T⟯), add_zero] at h1
  rw [h1, ← e]
  rfl

theorem trdeg_sup_adjoin_le (l : IntermediateField k Ω) (T : Ω) :
    Algebra.trdeg k (l ⊔ k⟮T⟯ : IntermediateField k Ω) ≤ Algebra.trdeg k l + 1 := by
  by_cases h : Transcendental l T
  · rw [trdeg_sup_adjoin_of_transcendental h]
  · rw [Transcendental, not_not] at h
    rw [trdeg_sup_adjoin_of_isIntegral h.isIntegral]; exact le_self_add

theorem trdeg_bot : Algebra.trdeg k (⊥ : IntermediateField k Ω) = 0 := by
  have : Algebra.IsAlgebraic k (⊥ : IntermediateField k Ω) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 x.2
    have : x = algebraMap k _ c := Subtype.ext hc.symm
    rw [this]; exact isAlgebraic_algebraMap c
  exact trdeg_eq_zero

theorem trdeg_adjoin_le_card (s : Finset Ω) :
    Algebra.trdeg k (IntermediateField.adjoin k (s : Set Ω)) ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : IntermediateField.adjoin k ((∅ : Finset Ω) : Set Ω) = ⊥ := by simp
    rw [e, trdeg_bot (k := k) (Ω := Ω)]; exact bot_le
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq, adjoin_union, sup_comm, Finset.card_insert_of_notMem ha]
    refine (trdeg_sup_adjoin_le _ a).trans ?_
    push_cast
    exact add_le_add ih le_rfl

theorem card_le_trdeg_of_algebraicIndependent {ι : Type} [Fintype ι] {f : ι → Ω} {L : IntermediateField k Ω} (hf : ∀ i, f i ∈ L)
    (h : AlgebraicIndependent k f) : (Fintype.card ι : Cardinal.{u}) ≤ Algebra.trdeg k L := by
  have h' : AlgebraicIndependent k (fun i => (⟨f i, hf i⟩ : L)) :=
    AlgebraicIndependent.of_comp L.val (by exact h)
  have := h'.lift_cardinalMk_le_trdeg
  simpa using this

end RankTranscendenceBounds
end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
