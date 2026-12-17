import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

class LogGeometryFoundations (k : Type u) [CommRing k] : Prop where
  base : ChartAxioms k
  grad : GradingProperties k
  var : VarietyProperties k
  normFin : NormalizationFinite k
  normInv : NormalizationInvariant k
  idls : IdealSheafProperties k
  icl : IntegralClosureProperties k
  normalizedBlowupProperties : NormalizedBlowupProperties k
  krull : KrullDomainProperty k
  valuation_point : ValuativePointProperties k
  nbl2 : NormalizedBlowupCalculus k
  closeGen : ExtensionByClosure k
  blowupBlowupEqBlowupMul : BlowupBlowupEqBlowupMul k
  model : ModelProperties k
  normalizedBlowupIsVariety : NormalizedBlowupIsVariety k
  pullbackIdealQuasiCoherent : PullbackIsAdmissibleIdeal k
  interInv : InvariantInter k
  monoInvZ : MonomialIdealInvariant k
  monomialExpansionMinExponents : MonomialExpansionMinimalExponents k
  mon3 : MonomialHullIsCoherentMonomial k
  extendByClosureMonomial : ExtendByClosureMonomial k
  selfModel : BaseIsModel k
  closeUp : ExtendByClosureIsQIdeal k
  openVariety : OpenSubsetIsVariety k
  piPow : BoundaryPowSubset k
  ltop : TubeTopologyContinuity k
  exists_eq_span_singleton_of_isGenericTranslate : PrincipalOfNormPowEqMonomial k
  sncReg : IsRegularLocalRingOfSnc k
  dom : DominatesAfterLogBlowup k

theorem baseProperty_of_frobeniusLiftBase {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
    {red : k →+* κ} {e m : ℕ} {s : Fin e → k} {t : Fin m → k} {φ : k →+* k} (hB : FrobeniusLiftBase k p κ red s t φ)
    (hFN : FiniteNormalization k) : LogGeometryFoundations k :=
  ⟨FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hB,
   FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.gradingProperties k hB,
   FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties k hB,
   FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizationFinite k hB hFN,
   FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizationInvariant k hB hFN,
   FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hB,
   FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.integralClosureProperties k hB,
   FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties k hB hFN,
   FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.krullDomainProperty k hB,
   FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties k hB,
   FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupCalculus k hB hFN,
   FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.extensionByClosure k hB,
   FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.blowupBlowupEqBlowupMul_of_frobeniusLiftBase k hB hFN,
   FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties k hB hFN,
   FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupIsVariety k hB hFN,
   FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.pullbackIsQIdeal k hB hFN,
   FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.invariantInter k hB,
   FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.monomialIdealInvariant k hB,
   FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.monomialExpansionMinimalExponents k hB,
   FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.monomialHullIsCoherentMonomial k hB hFN,
   FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.extendByClosureMonomial k hB hFN,
   FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.baseIsModel k hB hFN,
   FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.extendByClosure_isAdmissibleIdeal k hB hFN,
   FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.openSubsetIsVariety k hB,
   FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.boundaryPowSubset k hB hFN,
   FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.tubeTopologyContinuity k hB hFN,
   FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.principalOfNormPowEqMonomial k hB hFN,
   FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.isRegularLocalRingOfSnc k hB,
   FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.dominatesAfterLogBlowup k hB hFN⟩

namespace ModelAxioms
variable (k : Type u) [CommRing k] [LogGeometryFoundations k]
theorem chartAxioms : ChartAxioms k := LogGeometryFoundations.base
theorem gradingProperties : GradingProperties k := LogGeometryFoundations.grad
theorem varietyProperties : VarietyProperties k := LogGeometryFoundations.var
theorem normalizationFinite : NormalizationFinite k := LogGeometryFoundations.normFin
theorem idealSheafProperties : IdealSheafProperties k := LogGeometryFoundations.idls
theorem integralClosureProperty : IntegralClosureProperties k := LogGeometryFoundations.icl
theorem normalizedBlowupProperties : NormalizedBlowupProperties k := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogGeometryFoundations.normalizedBlowupProperties
theorem krullDomainProperty : KrullDomainProperty k := LogGeometryFoundations.krull
theorem pointProperties : ValuativePointProperties k := LogGeometryFoundations.valuation_point
theorem modelProperties : ModelProperties k := LogGeometryFoundations.model
theorem normalizedBlowupIsVariety : NormalizedBlowupIsVariety k := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogGeometryFoundations.normalizedBlowupIsVariety
theorem pullbackQuotientProperty : PullbackIsAdmissibleIdeal k := LogGeometryFoundations.pullbackIdealQuasiCoherent
theorem intersectionInvariance : InvariantInter k := LogGeometryFoundations.interInv
theorem monomialInvariance : MonomialIdealInvariant k := LogGeometryFoundations.monoInvZ
theorem isModelOfSelf : BaseIsModel k := LogGeometryFoundations.selfModel
end ModelAxioms

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
