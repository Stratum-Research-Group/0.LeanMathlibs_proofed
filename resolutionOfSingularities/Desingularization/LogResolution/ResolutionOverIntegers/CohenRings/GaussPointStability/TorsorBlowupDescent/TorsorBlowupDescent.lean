import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.ToroidalCase
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.TorsorBlowupLifting
universe u

variable (k : Type u) [CommRing k] [IsLocalRing k]

theorem torsorBlowupDescendsToLogBlowup_of_weightIdealMonomial (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hGrad : GradingProperties k) (hIdealSheafProperties : IdealSheafProperties k) (hVar : VarietyProperties k) (hNormalizedBlowupProperties : NormalizedBlowupProperties k)
    (hNormalizedBlowupCalculus : NormalizedBlowupCalculus k) (hIcl : IntegralClosureProperties k) (hIclInv : IntegralClosureInvariant k) (hBB : IteratedBlowupIsBlowup k) (hD1 : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ModelsDescendToTorusQuotient k) (hEqIntegralClosureOfEqIdealNorm : EqIntegralClosureOfEqIdealNorm k)
    (hIM : ForallFrobeniusLiftBase k fun _ t => IntegralClosureMonomialIdealIsMonomial k t) (hIP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.WeightIdealMonomialOnTorsorBlowup k) (hTL : TubeLiftsToTorsor k)
    (hDM : ForallFrobeniusLiftBase k fun _ t => MonomialNormDescendsFromSliceTorsor k t) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.TorsorBlowupDescendsToLogBlowup k :=
  toroidalCaseOfWeightIdealHypotheses k hIdealSheafProperties hVar hNormalizedBlowupProperties hNormalizedBlowupCalculus hIcl hIclInv hBB hIP (weightIdealCoherentHomogeneous_of_chartAxioms k hb hGrad hIdealSheafProperties hNormalizedBlowupProperties)
    (fun p _ κ _ _ red ee mt sb t ph hW0 hpu =>
      IntegralClosureMonomialIdeal.integralClosureMonomialOfTorsorNormRelation_of_descent k t hVar hNormalizedBlowupProperties hEqIntegralClosureOfEqIdealNorm (hIM p κ red ee mt sb t ph hW0 hpu) hTL
        (hDM p κ red ee mt sb t ph hW0 hpu)) hD1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
