import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension
universe u
variable (k : Type u) [CommRing k] [IsDomain k] [IsNoetherianRing k]

theorem chartAxioms : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing (k := k)

theorem gradingProperties : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.GradingProperties k :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.gradingProperties_of_chartAxioms (k := k) (chartAxioms k)

theorem varietyProperties : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.varietyProperties_of_gradingProperties (k := k) (chartAxioms k) (gradingProperties k)

theorem normalizationFinite [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k)] : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k :=
  @Fact.out (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k) _

theorem normalizationInvariant [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k)] : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant k :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizationInvariant_of_isNoetherianRing k (normalizationFinite k)

theorem idealSheafProperties : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties k :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealSheafProperties_of_varietyProperties (k := k) (chartAxioms k) (gradingProperties k) (varietyProperties k)

theorem integralClosureProperties : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IntegralClosureProperties k :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.integralClosureProperties_of_chartAxioms (k := k) (chartAxioms k)

theorem normalizedBlowupProperties [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k)] : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties k :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupProperties_of_normalizationFinite (k := k) (chartAxioms k) (gradingProperties k) (idealSheafProperties k) (normalizationFinite k) (normalizationInvariant k)

theorem integralClosureInvariant [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k)] : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IntegralClosureInvariant k :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.integralClosureInvariant_of_idealSheafProperties (k := k) (chartAxioms k) (gradingProperties k) (idealSheafProperties k) (normalizedBlowupProperties k)

theorem valuativeCriterion : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion k :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.valuativeCriterion_of_integralClosureProperties (k := k) (chartAxioms k) (integralClosureProperties k)

theorem krullDomainProperty : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.KrullDomainProperty k :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.krullDomainProperty_of_chartAxioms (k := k) (chartAxioms k)

theorem valuativePointProperties : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.valuativePointProperties (k := k) (integralClosureProperties k)

theorem normalizedBlowupCalculus [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k)] : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupCalculus k :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupCalculus_of_normalizedBlowupProperties (k := k) (chartAxioms k) (varietyProperties k) (idealSheafProperties k) (integralClosureProperties k) (normalizedBlowupProperties k) (valuativePointProperties k)

theorem extensionByClosure : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ExtensionByClosure k :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.extensionByClosure_of_properties (k := k) (chartAxioms k) (gradingProperties k) (varietyProperties k)

theorem blowupBlowupEqBlowupMul [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k)] : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.BlowupBlowupEqBlowupMul k :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.blowupBlowupEqBlowupMul_of_properties (k := k) (chartAxioms k) (varietyProperties k) (idealSheafProperties k) (integralClosureProperties k) (normalizedBlowupProperties k) (normalizedBlowupCalculus k)
    (extensionByClosure k)

theorem modelProperties [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k)] : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties k :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.modelProperties_of_chartAxioms (k := k) (chartAxioms k) (varietyProperties k) (idealSheafProperties k) (integralClosureProperties k) (integralClosureInvariant k) (valuativeCriterion k)
    (normalizedBlowupProperties k) (normalizedBlowupCalculus k) (valuativePointProperties k) (extensionByClosure k) (blowupBlowupEqBlowupMul k)

theorem idealNormsSeparatePoints [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k)] : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealNormsSeparatePoints k :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNormsSeparatePoints (k := k) (varietyProperties k) (idealSheafProperties k) (valuativePointProperties k) (extensionByClosure k) (modelProperties k)

theorem tubeTopologyContinuity [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k)] : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TubeTopologyContinuity k :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.tubeTopologyContinuity_of_idealNormsSeparatePoints (k := k) (varietyProperties k) (idealSheafProperties k) (valuativePointProperties k) (modelProperties k) (idealNormsSeparatePoints k)

theorem normalizedBlowupIsVariety [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k)] : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupIsVariety k :=
  (normalizedBlowupCalculus k).isVariety_normalizedBlowup

theorem seminormSpaceCompactTubesClosed [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k)] : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SeminormSpaceCompactTubesClosed k :=
  (tubeTopologyContinuity k).lcompact

theorem blowupOpenOfIdealNormEq [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k)] : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.BlowupOpenOfIdealNormEq k :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.blowupOpenOfIdealNormEq_of_blowupBlowupEqBlowupMul (k := k) (chartAxioms k) (varietyProperties k) (idealSheafProperties k) (integralClosureProperties k) (integralClosureInvariant k) (valuativeCriterion k)
    (normalizedBlowupProperties k) (normalizedBlowupCalculus k) (valuativePointProperties k) (extensionByClosure k) (blowupBlowupEqBlowupMul k)

theorem extendByClosure_isAdmissibleIdeal [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k)] : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ExtendByClosureIsQIdeal k :=
  (modelProperties k).closeUp

theorem openSubsetIsVariety : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.OpenSubsetIsVariety k :=
  (varietyProperties k).openVar

theorem pullbackIsQIdeal [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k)] : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PullbackIsAdmissibleIdeal k :=
  (modelProperties k).pullbackIdealQuasiCoherent

theorem baseIsModel [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k)] : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.BaseIsModel k :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.baseIsModel_of_normalizedBlowupIsVariety (k := k) (normalizedBlowupIsVariety k)

theorem monomialIdealIntersectColonPrime : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialIdealIntersectColonPrime k :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialIdealIntersectColonPrime_of_isNoetherianRing k

theorem monomialExpansionMinimalExponents : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialExpansionMinimalExponents k :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialExpansionMinimalExponents_of_isNoetherianRing k

theorem monomialIdealInvariant : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialIdealInvariant k :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialIdealInvariant (k := k) (chartAxioms k) (gradingProperties k) (varietyProperties k) (krullDomainProperty k)

theorem monomialHullIsCoherentMonomial [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k)] : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHullIsCoherentMonomial k :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialHullIsCoherentMonomial_of_monomialIdealInvariant (k := k) (chartAxioms k) (varietyProperties k) (idealSheafProperties k) (modelProperties k) (gradingProperties k) (monomialIdealIntersectColonPrime k)
    (monomialExpansionMinimalExponents k) (monomialIdealInvariant k)

theorem frameOfHomogeneousOpen [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k)] : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.FrameOfHomogeneousOpen k :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.frameOfHomogeneousOpen_of_gradingProperties (k := k) (chartAxioms k) (varietyProperties k) (gradingProperties k) (idealSheafProperties k) (modelProperties k)

theorem frameOfOpenTrivialGrading [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k)] : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.FrameOfOpenTrivialGrading k :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.frameOfOpenTrivialGrading_of_modelProperties (k := k) (varietyProperties k) (idealSheafProperties k) (modelProperties k)

theorem toricExtensionGradingExists : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionGradingExists k :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricExtensionGradingExists k

theorem toricExtensionDominatesUnique : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionDominatesUnique k :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricExtensionDominatesUnique k (chartAxioms k) (varietyProperties k)

theorem toricExtensionIsVariety [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k)] : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionIsVariety k :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricExtensionIsVariety_of_properties k (chartAxioms k) (gradingProperties k) (varietyProperties k) (idealSheafProperties k) (normalizedBlowupProperties k)

theorem toricExtensionPreservesIdeals [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k)] : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionPreservesIdeals k :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricExtensionPreservesIdeals k (chartAxioms k) (varietyProperties k) (idealSheafProperties k) (toricExtensionIsVariety k)

theorem toricExtensionBlowupComm [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k)] : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionBlowupComm k :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricExtensionBlowupComm_of_toricExtensionIsVariety k (chartAxioms k) (varietyProperties k) (idealSheafProperties k) (normalizedBlowupProperties k) (toricExtensionIsVariety k)

theorem toricExtensionTubeEq [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k)] : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionTubeEq k :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricExtensionTubeEq_of_toricExtensionIsVariety k (chartAxioms k) (varietyProperties k) (valuativePointProperties k) (toricExtensionIsVariety k)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension
