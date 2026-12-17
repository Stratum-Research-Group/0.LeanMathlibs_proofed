import Foliation.AllRanks.Resolution.InvariantStatements
import Foliation.AllRanks.Resolution.OneBlowupStatementsPartial
import Foliation.AllRanks.Resolution.RestrictionPersistsOnBlowupChart
import Foliation.AllRanks.Resolution.KummerChartChangeOfEquation

universe u

namespace Foliation.AllRanks.Resolution

theorem oneBlowup_statements :
    AnyUniverse.FieldsExtendUniquelyToChart.{u} ∧ AnyUniverse.BlowupChartIsDatum.{u} ∧ AnyUniverse.BlowupChartIndependentOfChoices.{u} ∧ AnyUniverse.InvariantDropsOnBlowupChart.{u} ∧ AnyUniverse.BlowupChartLocalizationWhereInvariantLess.{u} ∧ AnyUniverse.SymmetryLiftsToBlowupChart.{u} ∧ AnyUniverse.BlowupChartBaseChange.{u} ∧
    AnyUniverse.BlowupChartRestriction.{u} ∧ AnyUniverse.BlowupChartsCommonRootExtension.{u} ∧ AnyUniverse.BlowupChartScaleWeight.{u} ∧ AnyUniverse.ReesComponentIntegralOverPower.{u} ∧ AdjoinUnitRootIsDatum'.{u} ∧ AnyUniverse.PointwiseNearPrimeUniform.{u} :=
  let h := oneBlowup_statements_partial
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, blowupChartRestriction, kummerChart_independent_of_equation,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩

theorem invariant_and_oneBlowup_statements : (AnyUniverse.ContactsLeRankAndRunExists.{u} ∧ AnyUniverse.ReesClosureFG.{u} ∧ AnyUniverse.FreeBasisAdaptedToContacts.{u} ∧ AnyUniverse.ReesClosureIsLeastStable.{u} ∧ NextOrderAndContactExist'.{u} ∧ AnyUniverse.StageAlgebraEqInitialOfOrdersEqOne.{u} ∧
    AnyUniverse.InvariantIndependentOfContacts.{u} ∧ AnyUniverse.InvariantIndependentOfGenerators.{u} ∧ AnyUniverse.InvariantBaseChange.{u} ∧ InvariantEqOneConsOfRestriction'.{u} ∧ AnyUniverse.PolynomialExtensionRestrictsToBase.{u} ∧ AnyUniverse.LocalizedHypersurfaceRestrictsToEtale.{u} ∧ AnyUniverse.SymmetryHasDegreeZero.{u} ∧
    AnyUniverse.InvariantUpperSemicontinuous.{u} ∧ AnyUniverse.InvariantValuesWellOrdered.{u}) ∧
    (AnyUniverse.FieldsExtendUniquelyToChart.{u} ∧ AnyUniverse.BlowupChartIsDatum.{u} ∧ AnyUniverse.BlowupChartIndependentOfChoices.{u} ∧ AnyUniverse.InvariantDropsOnBlowupChart.{u} ∧ AnyUniverse.BlowupChartLocalizationWhereInvariantLess.{u} ∧ AnyUniverse.SymmetryLiftsToBlowupChart.{u} ∧ AnyUniverse.BlowupChartBaseChange.{u} ∧
    AnyUniverse.BlowupChartRestriction.{u} ∧ AnyUniverse.BlowupChartsCommonRootExtension.{u} ∧ AnyUniverse.BlowupChartScaleWeight.{u} ∧ AnyUniverse.ReesComponentIntegralOverPower.{u} ∧ AdjoinUnitRootIsDatum'.{u} ∧ AnyUniverse.PointwiseNearPrimeUniform.{u}) :=
  ⟨invariant_statements, oneBlowup_statements⟩

end Foliation.AllRanks.Resolution
