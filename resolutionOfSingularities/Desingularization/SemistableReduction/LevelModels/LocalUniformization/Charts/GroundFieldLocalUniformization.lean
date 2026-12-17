import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldPropositions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.MonomialDivisor
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.LogJacobian
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GaussExtensionExpNegEps
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GaussExtensionRationalRank
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GaussExtensionProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ValuationResidueField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.AtlasOfGaussExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ExpNegEps
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem logJacobianExistsAndMultiplicative_of_isGround (hg : IsGround k Ω w) (hDiv : DivisorOfMonomialIsMonomial k Ω w) : LogJacobianExistsAndMultiplicative k Ω w :=
  logJacobianExistsAndMultiplicative_of_dualDerivationsExist (dualDerivationsExist hg) (monomialProperties hg) hDiv

theorem logJacobianMonomialMultiplicative_of_isGround (hg : IsGround k Ω w) (hDiv : DivisorOfMonomialIsMonomial k Ω w) : LogJacobianMonomialMultiplicative k Ω w :=
  logJacobianMonomialMultiplicative_of_exists (logJacobianExistsAndMultiplicative_of_isGround hg hDiv) (localUniformizationOneRingDirected hg)

theorem ratRankResTrdegOfGaussExtension_of_isGround (hg : IsGround k Ω w) : RatRankResTrdegOfGaussExtension k Ω w :=
  haveI : _root_.Desingularization.PerfectBaseField k := _root_.Desingularization.PerfectBaseField.of_perfectField k
  ratRankResTrdegOfGaussExtension_of_abhyankarInequality (isAdmissibleBase hg) (HenselianValuations.HenselizationAndKrasner.abhyankarInequality (isAdmissibleBase hg))

theorem chartRingsNormal_of_perfectField {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] [PerfectField k] [IsAlgClosed Ω]
    (w : Valuation Ω ℝ≥0) (hw : HenselianValuations.IsAdmissibleBase k Ω w) : ChartRingsNormal k Ω w :=
  chartRingsNormal_of_chartHasStandardPresentation hw (chartHasStandardPresentation_of_existsMonogenicPresentation hw (existsMonogenicPresentation_of_isAdmissibleBase hw))

theorem atlasOfGaussExtension : ValuationAtlases.AtlasOfGaussExtension :=
  atlasOfGaussExtension_of_chartRingsNormal fun _ _ _ _ _ _ _ w hw => chartRingsNormal_of_perfectField w (Or.inr hw)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields
