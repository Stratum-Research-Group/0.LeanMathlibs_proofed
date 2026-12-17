import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.BoundaryPSpanningSteps
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.InitialState
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.CenterLocalization
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.SeparableRootFrobeniusClosure
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.PBasisOfAdicFiner
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.CompletionTransferAlongSteps
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ExchangeStepJacobianSet
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.RamifiedStepJacobianMembership
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.FoldedJacobianMembership
universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

theorem boundaryPSpanningStableUnderStepKind_isRecentreStepFull : BoundaryPSpanningStableUnderStepKind.{u} p (@fun _ _ _ w _ _ _ _ _ _ σ σ' rc => IsRecentreStepFull p w σ σ' rc) :=
  boundaryPSpanningStable_isRecentreStepFull (completionPBasisOfPBasisOfAdicFiner p) (refinementRingLocalWithPBasis (p := p)) (separableRootMemFrobeniusClosure p)
    (centerRingIsLocalNoetherianAdicWithPBasis (p := p))

theorem boundaryPSpanningStableUnderStepKind_isAdjoinRootStep : BoundaryPSpanningStableUnderStepKind.{u} p (@fun _ _ _ w _ _ _ _ _ _ σ σ' rc => IsAdjoinRootStep p w σ σ' rc) :=
  boundaryPSpanningStable_isAdjoinRootStep (completionPBasisOfPBasisOfAdicFiner p) (refinementRingLocalWithPBasis (p := p)) (separableRootMemFrobeniusClosure p)
    (centerRingIsLocalNoetherianAdicWithPBasis (p := p))

theorem existsInitialState : ExistsInitialState.{u} p := existsInitialState_of_stateRingProperties (centerRingIsLocalNoetherianAdicWithPBasis (p := p))

theorem boundaryPSpanningStableUnderStepKind_isExchangeStepFull_of_monomialsTransfer (hM1 : MonomialsTransferAlongStep.{u} p) (hJ : GeneratorsMemJacobianSet.{u} p) :
    BoundaryPSpanningStableUnderStepKind.{u} p (@fun _ _ _ w _ _ _ _ _ _ σ σ' rc => IsExchangeStepFull p w σ σ' rc) :=
  boundaryPSpanningStable_isExchangeStepFull (completionPBasisOfPBasisOfAdicFiner p) (refinementRingLocalWithPBasis (p := p)) (centerRingIsLocalNoetherianAdicWithPBasis (p := p)) hM1 hJ

theorem boundaryPSpanningStableUnderStepKind_isExchangeStepFull_of_generatorsMemJacobianSet (hJ : GeneratorsMemJacobianSet.{u} p) :
    BoundaryPSpanningStableUnderStepKind.{u} p (@fun _ _ _ w _ _ _ _ _ _ σ σ' rc => IsExchangeStepFull p w σ σ' rc) :=
  boundaryPSpanningStableUnderStepKind_isExchangeStepFull_of_monomialsTransfer p (monomials_transfer_along_step p) hJ

theorem boundaryPSpanningStableUnderStepKind_isRamifiedStepFull_of_foldedNextCoord (hF : FoldedNextCoordInInvariantSet.{u} p) :
    BoundaryPSpanningStableUnderStepKind.{u} p (@fun _ _ _ w _ _ _ _ _ _ σ σ' rc => IsRamifiedStepFull p w σ σ' rc) :=
  boundaryPSpanningStableUnderStepKind_isRamifiedStepFull_of_jacobianMembership (completionPBasisOfPBasisOfAdicFiner p) (centerRingIsLocalNoetherianAdicWithPBasis (p := p)) (monomials_transfer_along_step p)
    (jacobianMembership_of_foldedNextCoordInInvariantSet (completionPBasisOfPBasisOfAdicFiner p) (refinementRingLocalWithPBasis (p := p)) (centerRingIsLocalNoetherianAdicWithPBasis (p := p)) hF)

theorem boundaryPSpanningStableUnderStepKind_isExchangeStepFull : BoundaryPSpanningStableUnderStepKind.{u} p (@fun _ _ _ w _ _ _ _ _ _ σ σ' rc => IsExchangeStepFull p w σ σ' rc) :=
  boundaryPSpanningStableUnderStepKind_isExchangeStepFull_of_generatorsMemJacobianSet p (generatorsMemJacobianSet_of_localDominatedStateRing (centerRingIsLocalNoetherianAdicWithPBasis (p := p)))

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
