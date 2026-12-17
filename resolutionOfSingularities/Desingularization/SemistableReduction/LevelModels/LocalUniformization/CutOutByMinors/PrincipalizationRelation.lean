import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.IdealBoundsOnModels
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.PrincipalizationRelationProperties
universe u

theorem principalizationRelationProperties_of_standingHypotheses {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (H : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.StandingHypotheses vk) : PrincipalizationRelationProperties vk := by
  intro A w hw I I' J hI hI' hJ
  obtain ⟨R₀, C⟩ := exists_hasUniqueCenterIn H hw.1
  refine ⟨fun s₁ s₂ => modelBoundsIdealAt_trans H C hI hI' hJ s₁ s₂, fun s => modelBoundsIdealAt_unitIdeal H C hI s, fun s => ?_,
    fun R h g p => modelBoundsIdealAt_of_isPrincipalSubmodule H C hI hJ ⟨h.1, h.2⟩ g ?_, fun R h h' g => ⟨modelBoundsIdealAt_of_isPrincipalSubmodule H C hI hI' ⟨h.1, h.2⟩ g
      (C.isPrincipalSubmodule_span_of_isCenterInBlowup H hI'.1 ⟨h'.1, h'.2⟩), modelBoundsIdealAt_of_isPrincipalSubmodule H C hI' hI ⟨h'.1, h'.2⟩ g (C.isPrincipalSubmodule_span_of_isCenterInBlowup H hI.1 ⟨h.1, h.2⟩)⟩,
    fun R h s => exists_mem_monomials_idealNorm_eq H C hI hJ ⟨h.1, h.2⟩ s, ?_, normalizedBlowup_one A.F H.nv⟩
  · obtain ⟨R, hR, c, C', -⟩ := s
    exact ⟨R, ⟨hR, c⟩, ⟨C'⟩⟩
  · obtain ⟨g, hg⟩ := p
    rw [C.pullback_eq_span h.2 (C.le_of_center ⟨h.1, h.2⟩)] at hg
    exact ⟨g, SetLike.coe_injective hg⟩
  · have so := H.so _ _ A.F A.c
    have := (so.2 _ _ so.1 so.1).2.2 0
    rwa [idealPow_zero] at this
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
