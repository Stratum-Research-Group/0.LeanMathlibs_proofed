import Desingularization.SemistableReduction.ChartsOfValuations.ProductCharts
import Desingularization.SemistableReduction.ChartsOfValuations.ValuationIndependence
import Desingularization.SemistableReduction.ChartsOfValuations.NewtonIteration
import Desingularization.SemistableReduction.ChartsOfValuations.RankTrdegHenselization
import Desingularization.Statements

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization

namespace TranscendenceDegreeBounds
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem laurentMonomial_mem {ι : Type} [Fintype ι] {u : ι → Ω} {L : IntermediateField k Ω}
    (hu : ∀ i, u i ∈ L) (a : ι → ℤ) : laurentMonomial u a ∈ L :=
  prod_mem fun i _ => zpow_mem (hu i) _

theorem sameRatRankResTrdeg_of_henselization_eq (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {F K : IntermediateField k Ω}
    (h : henselization w F = henselization w K) : SameRatRankResTrdeg w F K := by
  have hB := Desingularization.SemistableReduction.ImmediateExtensions.HenselizationClosureDistance.henselizationIsImmediateIdempotent (k := k) w
  set E := Desingularization.SemistableReduction.ImmediateExtensions.HenselizationClosureDistance.henselization w F
  have hEF : (E : Set Ω) = henselization w F := rfl
  have hEK : (E : Set Ω) = henselization w K := hEF.trans h
  have h1 := IsImmediate.sameRatRankResTrdeg hw (fun x hx => (hB F).2.1 hx) ((hB F).2.2.2 E hEF).1
  have h2 := IsImmediate.sameRatRankResTrdeg hw (fun x hx => by
    have := (hB K).2.1 hx; rw [← hEK] at this; exact this) ((hB K).2.2.2 E hEK).1
  exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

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
    refine (_root_.Desingularization.SemistableReduction.Charts.TranscendenceDegreeBounds.trdeg_sup_adjoin_le_add_one _ a).trans ?_
    push_cast
    exact add_le_add ih le_rfl

end TranscendenceDegreeBounds
end Desingularization.SemistableReduction.Charts

