import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundationsOfFrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ToricPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
universe u

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem toricPrincipalizationOfGoodOverBase_of_frobeniusLiftBase (hB : FrobeniusLiftBase Λ p κ red s t φ) (hNF : NormalizationFinite Λ) (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LocalToricStructure Λ t)
    (hD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.StarSubdivision.StarSubdivisionDescription Λ t) (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.IsLogBlowupTransOfGoodOverBase Λ t) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPrincipalizationOfGoodOverBase Λ t :=
  toricPrincipalizationOfGoodOverBase_of_monomialColonPrime Λ t (chartAxioms_of_frobeniusLiftBase hB) (varietyProperties_of_frobeniusLiftBase hB) (idealSheafProperties_of_frobeniusLiftBase hB) (normalizedBlowupProperties_of_frobeniusLiftBase hNF hB) (monomialIdealIntersectColonPrime_of_frobeniusLiftBase hB) hL hD hC

theorem blowupFoundationsAndToricResolution_of_frobeniusLiftBase (hB : FrobeniusLiftBase Λ p κ red s t φ) (hFN : FiniteNormalization Λ) (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LocalToricStructure Λ t)
    (hD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.StarSubdivision.StarSubdivisionDescription Λ t) (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.IsLogBlowupTransOfGoodOverBase Λ t) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupFoundationsAndToricResolution Λ t :=
  blowupFoundationsAndToricResolution_of_finiteNormalization hB hFN (toricPrincipalizationOfGoodOverBase_of_frobeniusLiftBase hB (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization.normalizationFinite_of_finiteNormalization Λ hFN) hL hD hC)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ToricPrincipalization
