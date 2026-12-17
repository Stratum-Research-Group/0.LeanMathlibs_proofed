import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingPropertiesOfToricCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.MonomialSpanContraction
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood

universe u

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem contractMonomialSpanOfBlowup_of_baseChangeRelations (hB : FrobeniusLiftBase Λ p κ red s t φ) (hE : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ)
    (hBC : ToricChartBaseChangeRelations Λ) (hL : FlatOfFlatModRegularElement.{u}) (hFE : RegularOfFlatFormallyEtaleOverRegular.{0, u}) : ContractMonomialSpanOfBlowup Λ t :=
  LogResolutionFromFiniteNormalization.contractMonomialSpanOfBlowup_of_classSumNotMem hB (chartAxioms_of_frobeniusLiftBase hB) (varietyProperties_of_frobeniusLiftBase hB) (idealSheafProperties_of_frobeniusLiftBase hB) (normalizedBlowupProperties_of_frobeniusLiftBase (StarSubdivisionOfLocalToricStructure.normalizationFinite_of_frobeniusLiftBase hB) hB) hE hToricBaseChange
    (toricChartMonomialProperties_of_flatCriterion_of_formallyEtale Λ hL hFE) (MonomialValuation.classSumNotMemNonunitMonomialIdeal_of_baseChange (toricChartMonomialProperties_of_flatCriterion_of_formallyEtale Λ hL hFE) hBC)

theorem toricPrincipalizationOfGoodOverBase_of_baseChangeRelations (hB : FrobeniusLiftBase Λ p κ red s t φ) (hE : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ)
    (hBC : ToricChartBaseChangeRelations Λ) (hL : FlatOfFlatModRegularElement.{u}) (hFE : RegularOfFlatFormallyEtaleOverRegular.{0, u}) : ToricPrincipalizationOfGoodOverBase Λ t :=
  toricPrincipalizationOfGoodOverBase_of_contractMonomialSpan hB hE hToricBaseChange (contractMonomialSpanOfBlowup_of_baseChangeRelations hB hE hToricBaseChange hBC hL hFE) hL hFE

theorem blowupFoundationsAndToricResolution_of_baseChangeRelations (hB : FrobeniusLiftBase Λ p κ red s t φ) (hE : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ)
    (hBC : ToricChartBaseChangeRelations Λ) (hL : FlatOfFlatModRegularElement.{u}) (hFE : RegularOfFlatFormallyEtaleOverRegular.{0, u}) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupFoundationsAndToricResolution Λ t :=
  blowupFoundationsAndToricResolution_of_contractMonomialSpan hB hE hToricBaseChange (contractMonomialSpanOfBlowup_of_baseChangeRelations hB hE hToricBaseChange hBC hL hFE) hL hFE

theorem toricClosingProperties_of_baseChangeRelations (hB : FrobeniusLiftBase Λ p κ red s t φ) (hE : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ)
    (hBC : ToricChartBaseChangeRelations Λ) (hL : FlatOfFlatModRegularElement.{u}) (hFE : RegularOfFlatFormallyEtaleOverRegular.{0, u}) : ToricClosingProperties Λ t :=
  toricClosingProperties_of_contractMonomialSpan hB hE hToricBaseChange (contractMonomialSpanOfBlowup_of_baseChangeRelations hB hE hToricBaseChange hBC hL hFE) hL hFE

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread
