import Desingularization.LogResolution.StableChartRefinement.StabilizingChartTheorem
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization

theorem stabilizingChartTheorem_of_forall_atCorank {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (h : ∀ c, StabilizingChartTheoremAtCorank k Ω c) : StabilizingChartTheorem k Ω := by
  intro κg p _ _ _ _ _ hB K₀ j T hE hA hLevelUnique hV hF
  exact h (corank κg (adjoinTuple K₀ T)) κg p hB K₀ j T hE hA hLevelUnique hV hF rfl

theorem stabilizingChartTheoremAtCorank_of_corankZero_of_corankSucc {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (hb : StabilizingChartTheoremCorankZero k Ω) (hs : StabilizingChartTheoremCorankSucc k Ω) : ∀ c, StabilizingChartTheoremAtCorank k Ω c := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    rcases c with _ | c
    · exact hb
    · exact hs c fun c' hc' => ih c' (Nat.lt_succ_of_le hc')

theorem stabilizingChartTheoremAtCorank_realHahnSeries (hb : StabilizingChartTheoremCorankZeroHahn.{u}) (hs : StabilizingChartTheoremCorankSuccHahn.{u}) :
    Desingularization.LogResolution.AdditiveWords.StandingHypotheses.{u} fun k κ _ _ _ _ => ∀ c, StabilizingChartTheoremAtCorank k (Desingularization.AbsorbingWords.RealHahnSeries κ) c := by
  intro k κ _ _ _ _ _ p _ _ hrk
  exact stabilizingChartTheoremAtCorank_of_corankZero_of_corankSucc (hb k κ p hrk) (hs k κ p hrk)

theorem stabilizingChartTheorem_realHahnSeries (hb : StabilizingChartTheoremCorankZeroHahn.{u}) (hs : StabilizingChartTheoremCorankSuccHahn.{u}) :
    Desingularization.LogResolution.AdditiveWords.StandingHypotheses.{u} fun k κ _ _ _ _ => StabilizingChartTheorem k (Desingularization.AbsorbingWords.RealHahnSeries κ) := by
  intro k κ _ _ _ _ _ p _ _ hrk
  exact stabilizingChartTheorem_of_forall_atCorank (stabilizingChartTheoremAtCorank_realHahnSeries hb hs k κ p hrk)

end Desingularization.LogResolution.PushedBall
