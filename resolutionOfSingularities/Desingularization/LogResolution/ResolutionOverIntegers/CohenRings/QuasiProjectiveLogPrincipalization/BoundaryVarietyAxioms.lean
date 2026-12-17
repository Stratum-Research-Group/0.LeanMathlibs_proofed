import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

class HasBoundaryVarietyAxioms (k : Type u) [CommRing k] : Prop where
  base : ChartAxioms k
  grad : GradingProperties k
  var : VarietyProperties k
  idls : IdealSheafProperties k
  icl : IntegralClosureProperties k
  iclInv : IntegralClosureInvariant k
  valuation_point : ValuativePointProperties k
  normalizedBlowupProperties : NormalizedBlowupProperties k
  nbl2 : NormalizedBlowupCalculus k
  model : ModelProperties k
  normalizedBlowupIsVariety : NormalizedBlowupIsVariety k
  lCompact : SeminormSpaceCompactTubesClosed k
  cubeGrad : ToricExtensionGradingExists k
  cubeOver : ToricExtensionDominatesUnique k
  cubeVar : ToricExtensionIsVariety k
  cubeIdl : ToricExtensionPreservesIdeals k
  cubeTube : ToricExtensionTubeEq k
  krull : KrullDomainProperty k
  toricExtensionBlowupComm : ToricExtensionBlowupComm k

theorem hasBoundaryVariety_of_frobeniusLiftBase {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
    {red : k →+* κ} {e m : ℕ} {s : Fin e → k} {t : Fin m → k} {φ : k →+* k} (hB : FrobeniusLiftBase k p κ red s t φ) : HasBoundaryVarietyAxioms k :=
  have hFN := ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ k red e m s t φ hB
  ⟨FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hB, FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.gradingProperties k hB, FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties k hB, FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hB, FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.integralClosureProperties k hB, FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.integralClosureInvariant k hB hFN,
    FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties k hB, FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties k hB hFN, FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupCalculus k hB hFN, FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties k hB hFN, FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupIsVariety k hB hFN,
    FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.seminormSpaceCompactTubesClosed k hB hFN, FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.toricExtensionGradingExists k hB, FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.toricExtensionDominatesUnique k hB, FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.toricExtensionIsVariety k hB hFN, FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.toricExtensionPreservesIdeals k hB hFN,
    FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.toricExtensionTubeEq k hB hFN, FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.krullDomainProperty k hB, FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.toricExtensionBlowupComm k hB hFN⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
