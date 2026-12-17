import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.StableBlowupSteps
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Submodule
universe u

theorem logResolutionSteps_exist {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (H : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.StandingHypotheses vk) : ExistsMonomialBlowupOnGoodLocus vk := by
  intro A I Ψ hI hΨ
  obtain ⟨I', V, sI', s, ov⟩ := ExistsLogResolutionOfGoodLocus.exists_stable_stepAt_over_normalizedBlowup H A.pp A.c hI hΨ
  refine ⟨I', sI', ov, fun w hw => ⟨fun see => ?_, fun see => ?_⟩⟩
  · obtain ⟨R₀, C⟩ := exists_hasUniqueCenterIn H hw.1
    obtain ⟨R, h, -⟩ := existsUnique_isCenterInBlowup H C.tube hI.1
    obtain ⟨S, h', -⟩ := existsUnique_isCenterInBlowup H C.tube sI'.1
    have r := s.hasLogCoordinates_and_modelBoundsIdealAt_iff H A.pp C hI.1 sI'.1 h (C.good_pullback H hI.1 h see) h'
    have e := pointwiseEquivalent_of_seeEquivalent H A.pp C hI.1 sI'.1 isAdmissibleIdeal_top see r.2
    exact ⟨e.2, e.1⟩
  · obtain ⟨R₀, C⟩ := exists_hasUniqueCenterIn H hw.1
    obtain ⟨R, h, -⟩ := existsUnique_isCenterInBlowup H C.tube hI.1
    obtain ⟨S, h', -⟩ := existsUnique_isCenterInBlowup H C.tube sI'.1
    obtain ⟨g, hg⟩ := s.isPrincipalSubmodule_of_modelBoundsIdealAt H C hI.1 hΨ.1 h h' see
    refine ⟨S, h', g, ?_⟩
    rw [C.pullback_eq_span h'.2 (C.le_of_center h') Ψ, hg]; rfl
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
