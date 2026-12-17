import Desingularization.SemistableReduction.SncBlowups.PrincipalizingBlowupGoodLocus
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.MonomialBlowupLiesOver
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes Submodule
universe u

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.existsBlowupPrincipalizesGoodLocus {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupPrincipalizesGoodLocus k := by
  intro A I Ψ hI hΨ
  obtain ⟨I', V, sI', s, ov⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsLogResolutionGoodLocus.exists_isMonomialBlowupStep_liesOver H A.pp A.c hI hΨ
  refine ⟨I', sI', ov, fun w hw => ⟨fun see => ?_, fun see => ?_⟩⟩
  · obtain ⟨R₀, C⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_hasUniqueCenter H hw.1
    obtain ⟨R, h, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H C.tube hI.1
    obtain ⟨S, h', -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H C.tube sI'.1
    have r := s.isLogRegular_and_modelBoundsTaylorNorm_iff_of_blockChain H A.pp C hI.1 sI'.1 h (C.isLogRegular_of_modelBoundsTaylorNorm_of_blockChain H hI.1 h see) h'
    have e := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.boundsMutually_of_boundsSameQIdeals H A.pp C hI.1 sI'.1 isAdmissibleIdeal_top see r.2
    exact ⟨e.2, e.1⟩
  · obtain ⟨R₀, C⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_hasUniqueCenter H hw.1
    obtain ⟨R, h, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H C.tube hI.1
    obtain ⟨S, h', -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H C.tube sI'.1
    obtain ⟨g, hg⟩ := s.isPrincipalSubmodule_of_modelBoundsTaylorNorm_of_blockChain H C hI.1 hΨ.1 h h' see
    refine ⟨S, h', g, ?_⟩
    rw [C.pullback_eq_span h'.2 (C.le_of_isCenterInBlowup h') Ψ, hg]
    rfl

end Desingularization.SemistableReduction.SingularLocusIdeals
