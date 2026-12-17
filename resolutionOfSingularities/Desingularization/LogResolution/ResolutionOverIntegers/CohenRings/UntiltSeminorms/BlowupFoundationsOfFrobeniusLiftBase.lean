import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizationInvariance
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralClosureProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.InvarianceOfIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuativeCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.KrullDomain
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupCalculus
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ExtensionByClosure
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupOfBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuativePoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModel
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PointSeparationByIdealNorms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TubeTopology
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MinimalExponents
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialExtensionByClosure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FiniteNormalization.FiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ResolutionHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem chartAxioms_of_frobeniusLiftBase (hB : FrobeniusLiftBase Λ p κ red s t φ) : ChartAxioms Λ :=
  haveI := hB.isNoetherianRing_of_frobeniusLiftBase; chartAxioms_of_isNoetherianRing Λ

theorem gradingProperties_of_frobeniusLiftBase (hB : FrobeniusLiftBase Λ p κ red s t φ) : GradingProperties Λ :=
  gradingProperties_of_chartAxioms Λ (chartAxioms_of_frobeniusLiftBase hB)

theorem varietyProperties_of_frobeniusLiftBase (hB : FrobeniusLiftBase Λ p κ red s t φ) : VarietyProperties Λ :=
  varietyProperties_of_gradingProperties Λ (chartAxioms_of_frobeniusLiftBase hB) (gradingProperties_of_frobeniusLiftBase hB)

theorem idealSheafProperties_of_frobeniusLiftBase (hB : FrobeniusLiftBase Λ p κ red s t φ) : IdealSheafProperties Λ :=
  idealSheafProperties_of_varietyProperties (chartAxioms_of_frobeniusLiftBase hB) (gradingProperties_of_frobeniusLiftBase hB) (varietyProperties_of_frobeniusLiftBase hB)

theorem integralClosureProperties_of_frobeniusLiftBase (hB : FrobeniusLiftBase Λ p κ red s t φ) : IntegralClosureProperties Λ :=
  integralClosureProperties_of_chartAxioms Λ (chartAxioms_of_frobeniusLiftBase hB)

theorem valuativeCriterion_of_frobeniusLiftBase (hB : FrobeniusLiftBase Λ p κ red s t φ) : ValuativeCriterion Λ :=
  haveI := hB.isNoetherianRing_of_frobeniusLiftBase; valuativeCriterion_of_integralClosureProperties Λ (chartAxioms_of_frobeniusLiftBase hB) (integralClosureProperties_of_frobeniusLiftBase hB)

theorem krullDomainProperty_of_frobeniusLiftBase (hB : FrobeniusLiftBase Λ p κ red s t φ) : KrullDomainProperty Λ :=
  haveI := hB.isNoetherianRing_of_frobeniusLiftBase; krullDomainProperty_of_chartAxioms Λ (chartAxioms_of_frobeniusLiftBase hB)

theorem valuativePointProperties_of_frobeniusLiftBase (hB : FrobeniusLiftBase Λ p κ red s t φ) : ValuativePointProperties Λ :=
  valuativePointProperties Λ (integralClosureProperties_of_frobeniusLiftBase hB)

theorem extensionByClosure_of_frobeniusLiftBase (hB : FrobeniusLiftBase Λ p κ red s t φ) : ExtensionByClosure Λ :=
  extensionByClosure_of_properties Λ (chartAxioms_of_frobeniusLiftBase hB) (gradingProperties_of_frobeniusLiftBase hB) (varietyProperties_of_frobeniusLiftBase hB)

theorem monomialIdealIntersectColonPrime_of_frobeniusLiftBase (hB : FrobeniusLiftBase Λ p κ red s t φ) : MonomialIdealIntersectColonPrime Λ :=
  haveI := hB.isNoetherianRing_of_frobeniusLiftBase; monomialIdealIntersectColonPrime_of_isNoetherianRing Λ

theorem monomialExpansionMinimalExponents_of_frobeniusLiftBase (hB : FrobeniusLiftBase Λ p κ red s t φ) : MonomialExpansionMinimalExponents Λ :=
  haveI := hB.isNoetherianRing_of_frobeniusLiftBase; monomialExpansionMinimalExponents_of_isNoetherianRing Λ

theorem existsSeminormPointUnder : ExistsSeminormPointUnder Λ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.existsSeminormPointUnder Λ

theorem untiltPointHasSeminorm : UntiltPointHasSeminorm Λ t := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm Λ t

variable (hNF : NormalizationFinite Λ)
include hNF

theorem normalizationInvariant_of_frobeniusLiftBase (hB : FrobeniusLiftBase Λ p κ red s t φ) : NormalizationInvariant Λ :=
  haveI := hB.isNoetherianRing_of_frobeniusLiftBase; haveI := hB.isDomain; normalizationInvariant_of_isNoetherianRing Λ hNF

theorem normalizedBlowupProperties_of_frobeniusLiftBase (hB : FrobeniusLiftBase Λ p κ red s t φ) : NormalizedBlowupProperties Λ :=
  normalizedBlowupProperties_of_normalizationFinite Λ (chartAxioms_of_frobeniusLiftBase hB) (gradingProperties_of_frobeniusLiftBase hB) (idealSheafProperties_of_frobeniusLiftBase hB) hNF (normalizationInvariant_of_frobeniusLiftBase hNF hB)

theorem integralClosureInvariant_of_frobeniusLiftBase (hB : FrobeniusLiftBase Λ p κ red s t φ) : IntegralClosureInvariant Λ :=
  integralClosureInvariant_of_idealSheafProperties Λ (chartAxioms_of_frobeniusLiftBase hB) (gradingProperties_of_frobeniusLiftBase hB) (idealSheafProperties_of_frobeniusLiftBase hB) (normalizedBlowupProperties_of_frobeniusLiftBase hNF hB)

theorem normalizedBlowupCalculus_of_frobeniusLiftBase (hB : FrobeniusLiftBase Λ p κ red s t φ) : NormalizedBlowupCalculus Λ :=
  normalizedBlowupCalculus_of_normalizedBlowupProperties Λ (chartAxioms_of_frobeniusLiftBase hB) (varietyProperties_of_frobeniusLiftBase hB) (idealSheafProperties_of_frobeniusLiftBase hB) (integralClosureProperties_of_frobeniusLiftBase hB) (normalizedBlowupProperties_of_frobeniusLiftBase hNF hB) (valuativePointProperties_of_frobeniusLiftBase hB)

theorem blowupBlowupEqBlowupMul_of_frobeniusLiftBase (hB : FrobeniusLiftBase Λ p κ red s t φ) : BlowupBlowupEqBlowupMul Λ :=
  blowupBlowupEqBlowupMul_of_properties Λ (chartAxioms_of_frobeniusLiftBase hB) (varietyProperties_of_frobeniusLiftBase hB) (idealSheafProperties_of_frobeniusLiftBase hB) (integralClosureProperties_of_frobeniusLiftBase hB) (normalizedBlowupProperties_of_frobeniusLiftBase hNF hB)
    (normalizedBlowupCalculus_of_frobeniusLiftBase hNF hB) (extensionByClosure_of_frobeniusLiftBase hB)

theorem modelProperties_of_frobeniusLiftBase (hB : FrobeniusLiftBase Λ p κ red s t φ) : ModelProperties Λ :=
  modelProperties_of_chartAxioms Λ (chartAxioms_of_frobeniusLiftBase hB) (varietyProperties_of_frobeniusLiftBase hB) (idealSheafProperties_of_frobeniusLiftBase hB) (integralClosureProperties_of_frobeniusLiftBase hB) (integralClosureInvariant_of_frobeniusLiftBase hNF hB)
    (valuativeCriterion_of_frobeniusLiftBase hB) (normalizedBlowupProperties_of_frobeniusLiftBase hNF hB) (normalizedBlowupCalculus_of_frobeniusLiftBase hNF hB) (valuativePointProperties_of_frobeniusLiftBase hB) (extensionByClosure_of_frobeniusLiftBase hB)
    (blowupBlowupEqBlowupMul_of_frobeniusLiftBase hNF hB)

theorem idealNormsSeparatePoints_of_frobeniusLiftBase (hB : FrobeniusLiftBase Λ p κ red s t φ) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealNormsSeparatePoints Λ :=
  idealNormsSeparatePoints Λ (varietyProperties_of_frobeniusLiftBase hB) (idealSheafProperties_of_frobeniusLiftBase hB) (valuativePointProperties_of_frobeniusLiftBase hB) (extensionByClosure_of_frobeniusLiftBase hB) (modelProperties_of_frobeniusLiftBase hNF hB)

theorem tubeTopologyContinuity_of_frobeniusLiftBase (hB : FrobeniusLiftBase Λ p κ red s t φ) : TubeTopologyContinuity Λ :=
  tubeTopologyContinuity_of_idealNormsSeparatePoints Λ (varietyProperties_of_frobeniusLiftBase hB) (idealSheafProperties_of_frobeniusLiftBase hB) (valuativePointProperties_of_frobeniusLiftBase hB) (modelProperties_of_frobeniusLiftBase hNF hB) (idealNormsSeparatePoints_of_frobeniusLiftBase hNF hB)

theorem extendByClosureMonomial_of_frobeniusLiftBase (hB : FrobeniusLiftBase Λ p κ red s t φ) : ExtendByClosureMonomial Λ :=
  extendByClosureMonomial_of_modelProperties Λ (chartAxioms_of_frobeniusLiftBase hB) (varietyProperties_of_frobeniusLiftBase hB) (idealSheafProperties_of_frobeniusLiftBase hB) (modelProperties_of_frobeniusLiftBase hNF hB) (monomialIdealIntersectColonPrime_of_frobeniusLiftBase hB) (monomialExpansionMinimalExponents_of_frobeniusLiftBase hB)

theorem blowupFoundationsAndToricResolution_of_frobeniusLiftBase (hB : FrobeniusLiftBase Λ p κ red s t φ) (hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPrincipalizationOfGoodOverBase Λ t) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupFoundationsAndToricResolution Λ t :=
  ⟨chartAxioms_of_frobeniusLiftBase hB, gradingProperties_of_frobeniusLiftBase hB, varietyProperties_of_frobeniusLiftBase hB, idealSheafProperties_of_frobeniusLiftBase hB, normalizedBlowupProperties_of_frobeniusLiftBase hNF hB, extensionByClosure_of_frobeniusLiftBase hB, extendByClosureMonomial_of_frobeniusLiftBase hNF hB,
    krullDomainProperty_of_frobeniusLiftBase hB, normalizationInvariant_of_frobeniusLiftBase hNF hB, tubeTopologyContinuity_of_frobeniusLiftBase hNF hB, existsSeminormPointUnder, valuativePointProperties_of_frobeniusLiftBase hB, modelProperties_of_frobeniusLiftBase hNF hB, hT⟩

end

theorem blowupFoundationsAndToricResolution_of_finiteNormalization {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime]
    {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ}
    {φ : Λ →+* Λ} (hB : FrobeniusLiftBase Λ p κ red s t φ) (hFN : FiniteNormalization Λ)
    (hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPrincipalizationOfGoodOverBase Λ t) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupFoundationsAndToricResolution Λ t :=
  blowupFoundationsAndToricResolution_of_frobeniusLiftBase (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization.normalizationFinite_of_finiteNormalization Λ hFN) hB hT

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
