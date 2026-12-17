import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.MonomialSeminormOfCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.BoundaryNormOnUntilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SncOfProductChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TiltConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltSeminormPointsCoverOfMoveRefinement in
theorem tiltSeminormPointsCoverOfMoveRefinement_of_productIsSnc (hS : ∀ (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k], IsSncProdChartOfIsSnc k) : TiltSeminormPointsCoverOfMoveRefinement.{u} :=
  tiltSeminormPointsCoverOfMoveRefinement_of_modelIsSnc (boundaryNormEqOfLiesOver_of_monomial boundaryNormEqMonomialOnModel boundaryNormEqMonomialOnUntilt monomialSeminormEqOfCorrespondence) (modelIsSnc_of_modelIsSncOnBoundary (modelIsSncOnBoundary_of_productIsSnc hS))

theorem tiltSeminormPointsCover_of_moveRefinement (h : TiltSeminormPointsCoverOfMoveRefinement.{u}) : TiltSeminormPointsCover.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy
  exact h p O Vp Λ kb red t KV F eqv V Tv r₀ om om hstd yy

theorem tiltSeminormPointsCover_of_productIsSnc (hS : ∀ (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k], TiltSeminormPointsCoverOfMoveRefinement.IsSncProdChartOfIsSnc k) :
    TiltSeminormPointsCover.{u} :=
  tiltSeminormPointsCover_of_moveRefinement (tiltSeminormPointsCoverOfMoveRefinement_of_productIsSnc hS)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
