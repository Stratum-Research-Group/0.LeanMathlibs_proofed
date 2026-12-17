import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldConsequences
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.PerronBasisChange
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.PerronWithKernel
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.MonogenicPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.StandardPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.MonomialPropertiesOfAdmissibleBase
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.SeparatingResidueBasis
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartOfParameters
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ExtensionSameResidue
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ToricRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ResidueTranscendentalOrMinpoly
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.AlgebraicResidueLiftIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ExtensionTranscendentalResidue
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.HenselizationDescentProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ValuationResidueField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ResidueIndependence.RationalRankResidueTrdeg
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldPropositions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ToricChartAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.LocalUniformizationOneRing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.MinDegreeDescent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.NewtonIteration
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartRefinementMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.LocalUniformizationReductions
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

abbrev IsGround (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω))

variable {k : Type u} [Field k] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

omit [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] in
theorem isAdmissibleBase (hg : IsGround k Ω w) : HenselianValuations.IsAdmissibleBase k Ω w := Or.inr hg

theorem existsPositiveBasis : ExistsPositiveBasis := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.existsPositiveBasis

theorem perronWithKernel : PerronWithKernel := perronWithKernel_of_existsPositiveBasis existsPositiveBasis

theorem perronMultiplicative (hg : IsGround k Ω w) : PerronMultiplicative k Ω w := perronMultiplicative_of_isAdmissibleBase perronWithKernel (isAdmissibleBase hg)

theorem existsMonogenicPresentation (hg : IsGround k Ω w) : ExistsMonogenicPresentation k Ω w := existsMonogenicPresentation_of_isAdmissibleBase (isAdmissibleBase hg)

theorem chartHasStandardPresentation (hg : IsGround k Ω w) : ChartHasStandardPresentation k Ω w := chartHasStandardPresentation_of_existsMonogenicPresentation (isAdmissibleBase hg) (existsMonogenicPresentation hg)

theorem standardEtaleForm (hg : IsGround k Ω w) : StandardEtaleForm k Ω w := standardEtaleForm_of_existsMonogenicPresentation (isAdmissibleBase hg) (existsMonogenicPresentation hg)

theorem monomialProperties (hg : IsGround k Ω w) : MonomialProperties k Ω w := monomialProperties_of_isAdmissibleBase (isAdmissibleBase hg)

theorem existsSeparatingResidueBasis (hg : IsGround k Ω w) : ExistsSeparatingResidueBasis k Ω w := existsSeparatingResidueBasis_of_isAlgClosedNontrivialCountableValued hg

theorem chartExistsOfParameters (hg : IsGround k Ω w) : ChartExistsOfParameters k Ω w :=
  chartExistsOfParameters_of_abhyankarInequality (isAdmissibleBase hg) (HenselianValuations.HenselizationAndKrasner.abhyankarInequality (isAdmissibleBase hg)) (existsSeparatingResidueBasis hg)

theorem chartExtendsSameResidue : ChartExtendsSameResidue k Ω w := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.chartExtendsSameResidue

theorem existsToricRefinement (hg : IsGround k Ω w) : ExistsToricRefinement k Ω w := existsToricRefinement_of_isAlgClosedNontrivialCountableValued hg

theorem residueTranscendentalOrMinpoly : ResidueTranscendentalOrMinpoly k Ω w := residueTranscendentalOrMinpoly_of_isAlgClosed

theorem chartExtendsTranscendentalResidue : ChartExtendsTranscendentalResidue k Ω w := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.chartExtendsTranscendentalResidue

theorem localUniformizationOneRingDirected (hg : IsGround k Ω w) : LocalUniformizationOneRingDirected k Ω w := localUniformizationOneRingDirected_of_existsToricRefinement (isAdmissibleBase hg) (existsToricRefinement hg)

theorem descentChartOfMinDegree (hg : IsGround k Ω w) : DescentChartOfMinDegree k Ω w := descentChartOfMinDegree_of_monomialProperties (monomialProperties hg)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields
