import Desingularization.SemistableReduction.StableCharts.FlowStabilization
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization

theorem flowStabilizationAllCoranks_of_forall {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (h : ∀ c, FlowStabilizationAtCorank k Ω c) : FlowStabilizationAllCoranks k Ω := by
  intro p _ _ _ _ _ hB K₀ j T hE hA hLevelUnique hV hF
  exact h (corank (adjoinTuple K₀ T)) p hB K₀ j T hE hA hLevelUnique hV hF rfl

theorem forall_flowStabilizationAtCorank {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (hb : FlowStabilizationCorankZero k Ω) (hs : FlowStabilizationCorankSucc k Ω) : ∀ c, FlowStabilizationAtCorank k Ω c := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    rcases c with _ | c
    · exact hb
    · exact hs c fun c' hc' => ih c' (Nat.lt_succ_of_le hc')

theorem forall_flowStabilizationAtCorank_realHahnSeries (hb : FlowStabilizationCorankZeroHahn.{u}) (hs : FlowStabilizationCorankSuccHahn.{u}) :
    Desingularization.SemistableReduction.EquivariantActions.UnderStandingHypotheses.{u} fun k κ _ _ _ _ => ∀ c, FlowStabilizationAtCorank k (Desingularization.AbsorbingWords.RealHahnSeries κ) c := by
  intro k κ _ _ _ _ _ p _ _ hrk
  exact forall_flowStabilizationAtCorank (hb k κ p hrk) (hs k κ p hrk)

theorem flowStabilizationAllCoranks_realHahnSeries (hb : FlowStabilizationCorankZeroHahn.{u}) (hs : FlowStabilizationCorankSuccHahn.{u}) :
    Desingularization.SemistableReduction.EquivariantActions.UnderStandingHypotheses.{u} fun k κ _ _ _ _ => FlowStabilizationAllCoranks k (Desingularization.AbsorbingWords.RealHahnSeries κ) := by
  intro k κ _ _ _ _ _ p _ _ hrk
  exact flowStabilizationAllCoranks_of_forall (forall_flowStabilizationAtCorank_realHahnSeries hb hs k κ p hrk)

end Desingularization.SemistableReduction.FormalFlows
