import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ProductChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ProductChartsCofinal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GaussExtensionLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.UniquePointWithCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.NearPointsLipschitz
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem existsProductChart_of_isGround (hg : IsGround k Ω w) : ExistsProductChart k Ω w :=
  existsProductChart_of_existsToricRefinement (isAdmissibleBase hg) (HenselianValuations.HenselizationAndKrasner.abhyankarInequality (isAdmissibleBase hg)) (ratRankResTrdegOfGaussExtension_of_isGround hg) (perronMultiplicative hg) chartExtendsSameResidue chartExtendsTranscendentalResidue
    (existsToricRefinement hg)

theorem productChartsCofinal_of_isGround (hg : IsGround k Ω w) : ProductChartsCofinal k Ω w :=
  productChartsCofinal_of_existsToricRefinement (existsProductChart_of_isGround hg) (existsToricRefinement hg)

theorem expNegEpsMonotoneInGaussExtension_of_isGround (hg : IsGround k Ω w) (hDiv : DivisorOfMonomialIsMonomial k Ω w) : ExpNegEpsMonotoneInGaussExtension k Ω w :=
  expNegEpsMonotoneInGaussExtension_of_productChartsCofinal (dualDerivationsExist hg) (logJacobianExistsAndMultiplicative_of_isGround hg hDiv) (productChartsCofinal_of_isGround hg)

theorem localUniformizationGaussExtension_of_isGround (hg : IsGround k Ω w) (hDiv : DivisorOfMonomialIsMonomial k Ω w) : LocalUniformizationGaussExtension k Ω w :=
  haveI : _root_.Desingularization.PerfectBaseField k := _root_.Desingularization.PerfectBaseField.of_perfectField k
  localUniformizationGaussExtension_of_productChartsCofinal (productChartsCofinal_of_isGround hg) (expNegEpsMonotoneInGaussExtension_of_isGround hg hDiv) (existsProductChart_of_isGround hg)

theorem existsUniquePointWithCoordinates_of_isGround (hg : IsGround k Ω w) : ExistsUniquePointWithCoordinates k Ω w :=
  existsUniquePointWithCoordinates_of_chartHasStandardPresentation (chartHasStandardPresentation hg)

theorem nearPointsLipschitz_of_isGround (hg : IsGround k Ω w) : NearPointsLipschitz k Ω w :=
  nearPointsLipschitz_of_chartHasStandardPresentation (chartHasStandardPresentation hg) (monomialProperties hg)

theorem expNegEpsBoundedMonotoneTendsToOne_of_isGround (hg : IsGround k Ω w) (hDiv : DivisorOfMonomialIsMonomial k Ω w) : ExpNegEpsBoundedMonotoneTendsToOne k Ω w :=
  expNegEpsBoundedMonotoneTendsToOne_of_logJacobian (logJacobianMonomialMultiplicative_of_isGround hg hDiv) (logJacobianExistsAndMultiplicative_of_isGround hg hDiv) (localUniformizationOneRingDirected hg)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields
