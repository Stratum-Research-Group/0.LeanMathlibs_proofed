import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.AbhyankarInequality.HenselianValuationTheorems
import Desingularization.SemistableReduction.ChartsOfValuations.PerronAlgorithm
import Desingularization.SemistableReduction.ChartsOfValuations.PerronLattice
import Desingularization.SemistableReduction.ChartsOfValuations.MonogenicPresentation
import Desingularization.SemistableReduction.ChartsOfValuations.MonicStandardPresentation
import Desingularization.SemistableReduction.ChartsOfValuations.StandardPresentationChart
import Desingularization.SemistableReduction.ChartsOfValuations.CoordinateIdealsPrime
import Desingularization.SemistableReduction.ChartsOfValuations.ChartMonomialProperties
import Desingularization.SemistableReduction.ChartsOfValuations.SeparatingResidueBasis
import Desingularization.SemistableReduction.ChartsOfValuations.ChartOfParameters
import Desingularization.SemistableReduction.ChartsOfValuations.SameResidueFieldExtension
import Desingularization.SemistableReduction.ChartsOfValuations.ToricChartRefinement
import Desingularization.SemistableReduction.ChartsOfValuations.ResidueTranscendenceDichotomy
import Desingularization.SemistableReduction.ChartsOfValuations.AlgebraicResidueExtension
import Desingularization.SemistableReduction.ChartsOfValuations.TranscendentalResidueExtension
import Desingularization.SemistableReduction.ChartsOfValuations.TranscendentalAdjoinChart
import Desingularization.SemistableReduction.ChartsOfValuations.ToricAdjoinChart
import Desingularization.SemistableReduction.ChartsOfValuations.SingleModelMonomialization
import Desingularization.SemistableReduction.ChartsOfValuations.MinDegreeDescent
import Desingularization.SemistableReduction.ChartsOfValuations.ChartDescent
import Desingularization.SemistableReduction.ChartsOfValuations.RegularParametersTrdeg
import Desingularization.SemistableReduction.ChartsOfValuations.ChartRegularity
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationOfRestriction
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationToRestriction
import Desingularization.SemistableReduction.ChartsOfValuations.RestrictionAmbientEquivalence
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialValuationUniformization
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductions
import Desingularization.SemistableReduction.ChartsOfValuations.NewtonIteration
import Desingularization.SemistableReduction.ChartsOfValuations.ValuationIndependence
import Desingularization.SemistableReduction.AbhyankarInequality.ValuationExtensionProperties
import Desingularization.SemistableReduction.ChartsOfValuations.ToricRefinement
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts.TrivialOnBase
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem perronPositiveBasis : PerronPositiveBasis := Desingularization.SemistableReduction.Charts.perronPositiveBasis

theorem perronLattice : PerronLattice := perronLattice_of_perronPositiveBasis perronPositiveBasis

omit [IsAlgClosed Ω] in
theorem perronMultiplicative : PerronMultiplicative Ω w := perronMultiplicative_of_perronLattice perronLattice

theorem existsMonogenicPresentation_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : ExistsMonogenicPresentation k Ω w := existsMonogenicPresentation_of_trivial_on_base hw

theorem chartHasMonicStandardPresentation_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : ChartHasMonicStandardPresentation k Ω w := chartHasMonicStandardPresentation_of_existsMonogenic hw (existsMonogenicPresentation_of_isTrivialOnBase hw)

theorem chartOfStandardPresentation_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : ChartOfStandardPresentation k Ω w := chartOfStandardPresentation_of_isAlgClosed hw

theorem coordinateIdealsPrime_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : CoordinateIdealsPrime k Ω w :=
  coordinateIdealsPrime_of_monicStandardPresentation hw (chartHasMonicStandardPresentation_of_isTrivialOnBase hw)

theorem chartMonomialProperties_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : ChartMonomialProperties k Ω w :=
  chartMonomialProperties_of_coordinateIdealsPrime hw (coordinateIdealsPrime_of_isTrivialOnBase hw)

theorem existsSeparatingResidueBasis_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : ExistsSeparatingResidueBasis k Ω w := existsSeparatingResidueBasis_of_isAlgClosed hw

theorem chartExistsOfParameters_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : ChartExistsOfParameters k Ω w :=
  chartExistsOfParameters_of_abhyankarInequality hw (ImmediateExtensions.HenselizationPropositions.abhyankarInequality hw) (existsSeparatingResidueBasis_of_isTrivialOnBase hw)

theorem chartExtendsSameResidueField_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : ChartExtendsSameResidueField k Ω w := chartExtendsSameResidueField_of_isAlgClosed hw

theorem existsToricRefinement_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : ExistsToricRefinement k Ω w :=
  existsToricRefinement_of_perronMultiplicative hw perronMultiplicative (chartExtendsSameResidueField_of_isTrivialOnBase hw)

theorem residueTranscendentalOrHasMinpoly_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : ResidueTranscendentalOrHasMinpoly k Ω w := residueTranscendentalOrHasMinpoly_of_isAlgClosed hw

theorem chartExtendsAlgebraicResidue_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : ChartExtendsAlgebraicResidue k Ω w := chartExtendsAlgebraicResidue_of_chartExists hw (chartExistsOfParameters_of_isTrivialOnBase hw)

theorem chartExtendsTranscendentalResidue_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : ChartExtendsTranscendentalResidue k Ω w := chartExtendsTranscendentalResidue_of_isAlgClosed hw

theorem toricChartAdjoin_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : ToricChartAdjoin k Ω w :=
  toricChartAdjoin_of_abhyankarInequality hw (ImmediateExtensions.HenselizationPropositions.abhyankarInequality hw) (residueTranscendentalOrHasMinpoly_of_isTrivialOnBase hw) (chartExtendsAlgebraicResidue_of_isTrivialOnBase hw) perronMultiplicative

theorem localMonomializationSingleModel_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : LocalMonomializationSingleModelAndDirected k Ω w := localMonomializationSingleModelAndDirected_of_existsToricRefinement hw (existsToricRefinement_of_isTrivialOnBase hw)

theorem descendChartOfMinDegree_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : DescendChartOfMinDegree k Ω w :=
  descendChartOfMinDegree_of_abhyankarInequality hw (ImmediateExtensions.HenselizationPropositions.abhyankarInequality hw) (chartMonomialProperties_of_isTrivialOnBase hw)

theorem trdegEqOfRegularParameters_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : TrdegEqOfRegularParameters k Ω w := trdegEqOfRegularParameters_of_existsMonogenicPresentation hw (existsMonogenicPresentation_of_isTrivialOnBase hw)

theorem chartIsRegularLocalRing_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : ChartIsRegularLocalRing k Ω w :=
  chartIsRegularLocalRing_of_coordinateIdealsPrime hw (coordinateIdealsPrime_of_isTrivialOnBase hw)

theorem localUniformizationOfRestrict_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : LocalUniformizationOfRestrict k Ω w :=
  localUniformizationOfRestrict_of_abhyankarInequality hw (ImmediateExtensions.HenselizationPropositions.abhyankarInequality hw) (existsSeparatingResidueBasis_of_isTrivialOnBase hw) (trdegEqOfRegularParameters_of_isTrivialOnBase hw) (chartExistsOfParameters_of_isTrivialOnBase hw) (existsToricRefinement_of_isTrivialOnBase hw)

theorem localUniformizationToRestrict_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : LocalUniformizationToRestrict k Ω w :=
  localUniformizationToRestrict_of_chartIsRegularLocalRing hw (chartIsRegularLocalRing_of_isTrivialOnBase hw)

theorem localMonomializationIffAmbient_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : LocalMonomializationIffAmbient k Ω w :=
  localMonomializationIffAmbient_of_restrict hw (localUniformizationOfRestrict_of_isTrivialOnBase hw) (localUniformizationToRestrict_of_isTrivialOnBase hw)

theorem localUniformizationOfTrivial_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : LocalUniformizationOfTrivial k Ω w :=
  localUniformizationOfTrivial_of_chartExists hw (ImmediateExtensions.HenselizationPropositions.abhyankarInequality hw) (chartExistsOfParameters_of_isTrivialOnBase hw)

theorem toricRefinement_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : GoodCharts.ToricRefinement k Ω w :=
  toricRefinement_of_existsToricRefinement hw (existsToricRefinement_of_isTrivialOnBase hw) (chartMonomialProperties_of_isTrivialOnBase hw)

end Desingularization.SemistableReduction.Charts.TrivialOnBase
