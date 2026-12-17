import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SymmetryOfOpenMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.StableNormMonotoneAlongMove
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MovesSymmetric

universe u

theorem movesSymmetric : MovesSymmetric.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om omD hstd yy z z' hzz
  rcases hzz with h | h
  · obtain ⟨i, q, hq, hm⟩ := (yy.omY_eq z z').1 h
    left
    refine (yy.omY_eq z' z).2 ⟨i, q, hq, ?_⟩
    rcases hq with hq | hq
    · exact isOpenMove_symm_of_isMixedTaylorPresentation (yy.D.CA i) (yy.D.etale i).1 (yy.D.T_mem i) hq hm
    · exact isOpenMove_symm_of_isMixedTaylorPresentation (yy.D.CB i) (yy.D.etale i).2 (yy.D.T_mem i) hq hm
  · obtain ⟨i, hm⟩ := (yy.torY_eq z z').1 h
    right
    exact (yy.torY_eq z' z).2
      ⟨i, isOpenMove_symm_of_isTorusPresentation yy.A.F.G (yy.D.CA i) (yy.D.etale i).1 (yy.D.hom i).1 yy.D.isTor hm⟩

theorem stableNormConstAlongMoves : StableNormConstAlongMoves.{u} := forall_tiltCondition_of_le_of_symm stableNormLeAlongMove movesSymmetric

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
