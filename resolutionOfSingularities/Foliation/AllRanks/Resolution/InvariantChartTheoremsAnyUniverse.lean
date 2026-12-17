import Foliation.AllRanks.Resolution.OneBlowupStatements

universe u

namespace Foliation.AllRanks.Resolution.AnyUniverse

theorem invariant_and_chart_statements : (AnyUniverse.ContactsLeRankAndRunExists.{u} ∧ AnyUniverse.ReesClosureFG.{u} ∧ AnyUniverse.FreeBasisAdaptedToContacts.{u} ∧ AnyUniverse.ReesClosureIsLeastStable.{u} ∧ NextOrderAndContactExist'.{u} ∧ AnyUniverse.StageAlgebraEqInitialOfOrdersEqOne.{u} ∧ AnyUniverse.InvariantIndependentOfContacts.{u} ∧ AnyUniverse.InvariantIndependentOfGenerators.{u} ∧ AnyUniverse.InvariantBaseChange.{u} ∧ InvariantEqOneConsOfRestriction'.{u} ∧ AnyUniverse.PolynomialExtensionRestrictsToBase.{u} ∧ AnyUniverse.LocalizedHypersurfaceRestrictsToEtale.{u} ∧ AnyUniverse.SymmetryHasDegreeZero.{u} ∧ AnyUniverse.InvariantUpperSemicontinuous.{u} ∧ AnyUniverse.InvariantValuesWellOrdered.{u}) ∧
    (AnyUniverse.FieldsExtendUniquelyToChart.{u} ∧ AnyUniverse.BlowupChartIsDatum.{u} ∧ AnyUniverse.BlowupChartIndependentOfChoices.{u} ∧ AnyUniverse.InvariantDropsOnBlowupChart.{u} ∧ AnyUniverse.BlowupChartLocalizationWhereInvariantLess.{u} ∧ AnyUniverse.SymmetryLiftsToBlowupChart.{u} ∧ AnyUniverse.BlowupChartBaseChange.{u} ∧ AnyUniverse.BlowupChartRestriction.{u} ∧ AnyUniverse.BlowupChartsCommonRootExtension.{u} ∧ AnyUniverse.BlowupChartScaleWeight.{u} ∧ AnyUniverse.ReesComponentIntegralOverPower.{u} ∧ AdjoinUnitRootIsDatum'.{u} ∧ AnyUniverse.PointwiseNearPrimeUniform.{u}) :=
  invariant_and_oneBlowup_statements

theorem contactsLeRankAndRunExists : AnyUniverse.ContactsLeRankAndRunExists.{u} := invariant_and_chart_statements.1.1
theorem reesClosureFG : AnyUniverse.ReesClosureFG.{u} := invariant_and_chart_statements.1.2.1
theorem freeBasisAdaptedToContacts : AnyUniverse.FreeBasisAdaptedToContacts.{u} := invariant_and_chart_statements.1.2.2.1
theorem reesClosureIsLeastStable : AnyUniverse.ReesClosureIsLeastStable.{u} := invariant_and_chart_statements.1.2.2.2.1
theorem nextOrderAndContactExist : NextOrderAndContactExist'.{u} := invariant_and_chart_statements.1.2.2.2.2.1
theorem stageAlgebraEqInitialOfOrdersEqOne : AnyUniverse.StageAlgebraEqInitialOfOrdersEqOne.{u} := invariant_and_chart_statements.1.2.2.2.2.2.1
theorem invariantIndependentOfContacts : AnyUniverse.InvariantIndependentOfContacts.{u} := invariant_and_chart_statements.1.2.2.2.2.2.2.1
theorem invariantIndependentOfGenerators : AnyUniverse.InvariantIndependentOfGenerators.{u} := invariant_and_chart_statements.1.2.2.2.2.2.2.2.1
theorem invariantBaseChange : AnyUniverse.InvariantBaseChange.{u} := invariant_and_chart_statements.1.2.2.2.2.2.2.2.2.1
theorem invariantEqOneConsOfRestriction : InvariantEqOneConsOfRestriction'.{u} := invariant_and_chart_statements.1.2.2.2.2.2.2.2.2.2.1
theorem polynomialExtensionRestrictsToBase : AnyUniverse.PolynomialExtensionRestrictsToBase.{u} := invariant_and_chart_statements.1.2.2.2.2.2.2.2.2.2.2.1
theorem localizedHypersurfaceRestrictsToEtale : AnyUniverse.LocalizedHypersurfaceRestrictsToEtale.{u} := invariant_and_chart_statements.1.2.2.2.2.2.2.2.2.2.2.2.1
theorem symmetryHasDegreeZero : AnyUniverse.SymmetryHasDegreeZero.{u} := invariant_and_chart_statements.1.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem invariantUpperSemicontinuous : AnyUniverse.InvariantUpperSemicontinuous.{u} := invariant_and_chart_statements.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem invariantValuesWellOrdered : AnyUniverse.InvariantValuesWellOrdered.{u} := invariant_and_chart_statements.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2
theorem fieldsExtendUniquelyToChart : AnyUniverse.FieldsExtendUniquelyToChart.{u} := invariant_and_chart_statements.2.1
theorem blowupChartIsDatum : AnyUniverse.BlowupChartIsDatum.{u} := invariant_and_chart_statements.2.2.1
theorem blowupChartIndependentOfChoices : AnyUniverse.BlowupChartIndependentOfChoices.{u} := invariant_and_chart_statements.2.2.2.1
theorem invariantDropsOnBlowupChart : AnyUniverse.InvariantDropsOnBlowupChart.{u} := invariant_and_chart_statements.2.2.2.2.1
theorem blowupChartLocalizationWhereInvariantLess : AnyUniverse.BlowupChartLocalizationWhereInvariantLess.{u} := invariant_and_chart_statements.2.2.2.2.2.1
theorem symmetryLiftsToBlowupChart : AnyUniverse.SymmetryLiftsToBlowupChart.{u} := invariant_and_chart_statements.2.2.2.2.2.2.1
theorem blowupChartBaseChange : AnyUniverse.BlowupChartBaseChange.{u} := invariant_and_chart_statements.2.2.2.2.2.2.2.1
theorem blowupChartRestriction : AnyUniverse.BlowupChartRestriction.{u} := invariant_and_chart_statements.2.2.2.2.2.2.2.2.1
theorem blowupChartsCommonRootExtension : AnyUniverse.BlowupChartsCommonRootExtension.{u} := invariant_and_chart_statements.2.2.2.2.2.2.2.2.2.1
theorem blowupChartScaleWeight : AnyUniverse.BlowupChartScaleWeight.{u} := invariant_and_chart_statements.2.2.2.2.2.2.2.2.2.2.1
theorem reesComponentIntegralOverPower : AnyUniverse.ReesComponentIntegralOverPower.{u} := invariant_and_chart_statements.2.2.2.2.2.2.2.2.2.2.2.1
theorem adjoinUnitRootIsDatum : AdjoinUnitRootIsDatum'.{u} := invariant_and_chart_statements.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pointwiseNearPrimeUniform : AnyUniverse.PointwiseNearPrimeUniform.{u} := invariant_and_chart_statements.2.2.2.2.2.2.2.2.2.2.2.2.2

end Foliation.AllRanks.Resolution.AnyUniverse
