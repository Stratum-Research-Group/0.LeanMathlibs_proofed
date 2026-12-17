import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorusQuotientNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.HomogeneousChartQuotientIsChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.RadiusTorsorInvariantChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem torusQuotientNormalizedBlowupIsLogRegular_of_quotientChart (hFN : FiniteNormalization Λ) (hD1 : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ModelsDescendToTorusQuotient Λ) (hQuotHomogChartIsChart : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.QuotientOfHomogeneousChartIsChart Λ)
    (hTor : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.RadiusTorsorBlowupIsLogRegular Λ p red s t φ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.TorusQuotientNormalizedBlowupIsLogRegular Λ p κ red s t φ := by
  intro hB K K' _ _ _ _ _ _ _ _ j F W V' Nn Dd r T F' Wp Vp hW hV'o hV'ne hV'inv hr hTH hTO hWp hVp hne hinv hsnc
  have H : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealProductDescent.TorsorDescentHypotheses F.toEquivariantBoundaryVariety W V' Nn Dd r T F' Wp Vp :=
    ⟨hW, hV'o, hV'ne, hV'inv, hr, hTH, hTO, hWp, hVp, hne, hinv⟩
  obtain ⟨-, -, h3, h4⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealProductDescent.principal_and_exists_isBlowupModel_torusQuotient hD1 hQuotHomogChartIsChart (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) (BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.gradingProperties Λ hB)
    (BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN) (BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hB hFN) (BlowupFoundationsOfFrobeniusLift.normalizedBlowupIsVariety Λ hB hFN) H hsnc
  obtain ⟨h1, h2⟩ := hTor hB K K' j F W V' Nn Dd r T F' Wp Vp hW hV'o hV'ne hV'inv hr hTH hTO hWp hVp
    hne hinv hsnc
  exact ⟨h1, h2, h3, h4⟩

theorem torusQuotientNormalizedBlowupIsLogRegular_of_radiusTorsor (hFN : FiniteNormalization Λ) (hD1 : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ModelsDescendToTorusQuotient Λ) (hTor : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.RadiusTorsorBlowupIsLogRegular Λ p red s t φ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.TorusQuotientNormalizedBlowupIsLogRegular Λ p κ red s t φ := fun hB =>
  torusQuotientNormalizedBlowupIsLogRegular_of_quotientChart Λ p κ red s t φ hFN hD1
    (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.quotientOfHomogeneousChartIsChart_of_normalizationFinite Λ (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) (BlowupFoundationsOfFrobeniusLift.gradingProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.krullDomainProperty Λ hB) (BlowupFoundationsOfFrobeniusLift.normalizationFinite Λ hB hFN)) hTor hB

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorusQuotientLogRegularity
