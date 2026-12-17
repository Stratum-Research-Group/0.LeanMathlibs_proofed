import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.MonomialBlowupsOverPoints
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Submodule
universe u

theorem blowupMonomializesOnLogRegularLocus {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (H : Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.LocalResolutionHypotheses k) : BlowupMonomializesOnLogRegularLocus k := by
  intro A I Ψ hI hΨ
  obtain ⟨I', V, sI', s, ov⟩ := LogResolutionOfLogRegularLocus.exists_isMonomialBlowupAt_liesOver H A.pp A.c hI hΨ
  refine ⟨I', sI', ov, fun w hw => ⟨fun see => ?_, fun see => ?_⟩⟩
  · obtain ⟨R₀, C⟩ := exists_hasUniqueCenter H hw.1
    obtain ⟨R, h, -⟩ := existsUnique_isCenterInBlowup H C.tube hI.1
    obtain ⟨S, h', -⟩ := existsUnique_isCenterInBlowup H C.tube sI'.1
    have r := s.isLogRegular_and_modelControlsIdealAt_iff H A.pp C hI.1 sI'.1 h (C.isLogRegular_of_modelControlsIdealAt H hI.1 h see) h'
    have e := seeEachOther_of_seeEquivalent H A.pp C hI.1 sI'.1 isAdmissibleIdeal_top see r.2
    exact ⟨e.2, e.1⟩
  · obtain ⟨R₀, C⟩ := exists_hasUniqueCenter H hw.1
    obtain ⟨R, h, -⟩ := existsUnique_isCenterInBlowup H C.tube hI.1
    obtain ⟨S, h', -⟩ := existsUnique_isCenterInBlowup H C.tube sI'.1
    obtain ⟨g, hg⟩ := s.isPrincipalSubmodule H C hI.1 hΨ.1 h h' see
    refine ⟨S, h', g, ?_⟩
    rw [C.pullback_eq_span h'.2 (C.le_of_isCenterInBlowup h') Ψ, hg]
    rfl

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
