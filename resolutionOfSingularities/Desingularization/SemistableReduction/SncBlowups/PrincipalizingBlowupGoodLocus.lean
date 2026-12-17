import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.MonomialBlowupLiesOver
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes Submodule
universe u

theorem existsBlowupPrincipalizesGoodLocus {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (H : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.Hypotheses k) : ExistsBlowupPrincipalizesGoodLocus k := by
  intro A I Ψ hI hΨ
  obtain ⟨I', V, sI', s, ov⟩ := ExistsLogResolutionGoodLocus.exists_isMonomialBlowupStep_liesOver H A.pp A.c hI hΨ
  refine ⟨I', sI', ov, fun w hw => ⟨fun see => ?_, fun see => ?_⟩⟩
  · obtain ⟨R₀, C⟩ := exists_hasUniqueCenter H hw.1
    obtain ⟨R, h, -⟩ := existsUnique_isCenterInBlowup H C.tube hI.1
    obtain ⟨S, h', -⟩ := existsUnique_isCenterInBlowup H C.tube sI'.1
    have r := s.isLogRegular_and_modelBoundsTaylorNorm_iff H A.pp C hI.1 sI'.1 h (C.isLogRegular_of_modelBoundsTaylorNorm H hI.1 h see) h'
    have e := boundsMutually_of_boundsSameQIdeals H A.pp C hI.1 sI'.1 isAdmissibleIdeal_top see r.2
    exact ⟨e.2, e.1⟩
  · obtain ⟨R₀, C⟩ := exists_hasUniqueCenter H hw.1
    obtain ⟨R, h, -⟩ := existsUnique_isCenterInBlowup H C.tube hI.1
    obtain ⟨S, h', -⟩ := existsUnique_isCenterInBlowup H C.tube sI'.1
    obtain ⟨g, hg⟩ := s.isPrincipalSubmodule_of_modelBoundsTaylorNorm H C hI.1 hΨ.1 h h' see
    refine ⟨S, h', g, ?_⟩
    rw [C.pullback_eq_span h'.2 (C.le_of_isCenterInBlowup h') Ψ, hg]
    rfl

end Desingularization.SemistableReduction.SingularLocusIdeals
