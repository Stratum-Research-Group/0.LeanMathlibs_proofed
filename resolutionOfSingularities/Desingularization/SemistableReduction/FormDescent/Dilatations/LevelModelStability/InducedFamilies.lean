import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.FiniteChartCover
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.MappedSubalgebra
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.InducedFamilies
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.VerticalLocalization
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.RadicalMonomialProperty
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.FiniteChartCover
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.ResidueChartSpec
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.ChartDominationOfFormValuation
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.CoefficientPreservation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.UnitScalingRadical
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.StandingHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.LogBlowupsAndGaussPoints
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.FormValuationHypotheses
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.FormDescent.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.GroundResidueMap
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersOverIntegers
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem existsInducedFamilies_of_radiusIsMonomial [Desingularization.PerfectBaseField kk] (hLevelModelStrictStability : LevelModelStrictStability g) (hs : ExistsFormModelOfDefinedOverForm.{u}) (hO : GroundValuationHypotheses g)
    (hL : ∀ {K : Type u} [Field K] [Algebra g.Eb K] (M : FunctionFieldForm g K), FormValuationHypotheses M) (hN : IsMaximalIdealOfLocalForm.{u})
    (hFormOfVerticalLocalization : FormOfVerticalLocalization.{u}) (hDn : IsLocalizationOfChartAtVertical g) (hRM : RadiusIsMonomial g) (hMR : MonomialResidueIsMonomial g) : ExistsInducedFamilies g :=
  existsInducedFamilies_of_strictStability hLevelModelStrictStability (existsFiniteChartCover_of_levelModelStrictStability hLevelModelStrictStability hs hL) (residueChartSpec_of_formValuationHypotheses hL)
    (existsResidueMapAndCenter_of_isMaximalIdeal hN hFormOfVerticalLocalization hO.base hO.var (chartLeOfDominates_of_formValuationHypotheses hs hL)) hDn hRM hMR (residueAlgebraBaseChange kk)

theorem existsInducedFamilies_of_levelModelStrictStability [Desingularization.PerfectBaseField kk] (hLevelModelStrictStability : LevelModelStrictStability g) (hs : ExistsFormModelOfDefinedOverForm.{u}) (hO : GroundValuationHypotheses g)
    (hL : ∀ {K : Type u} [Field K] [Algebra g.Eb K] (M : FunctionFieldForm g K), FormValuationHypotheses M) (hN : IsMaximalIdealOfLocalForm.{u})
    (hFormOfVerticalLocalization : FormOfVerticalLocalization.{u}) (hMR : MonomialResidueIsMonomial g) : ExistsInducedFamilies g :=
  existsInducedFamilies_of_radiusIsMonomial hLevelModelStrictStability hs hO hL hN hFormOfVerticalLocalization (isLocalizationOfChartAtVertical g)
    (radicalMonomialProperty_of_pointProperty (existsResidueMapAndCenter_of_isMaximalIdeal hN hFormOfVerticalLocalization hO.base hO.var (chartLeOfDominates_of_formValuationHypotheses hs hL))) hMR

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
