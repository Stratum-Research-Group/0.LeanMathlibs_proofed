import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ZeroLocusComplement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.FiniteLevelDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.RankOneValuationDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.VerticalPointDimensionFormula
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

structure ChartAlgebraHypotheses : Prop where
  coh : LocalSubalgebras.IsCoherentAtChartsAndPoints vk
  complementOfOpenIsZeroLocus : ComplementOfOpenIsZeroLocus vk
  coefFG : CoeffSpanFGOfFiniteLevel vk
  move_finite_level : MoveOfLevelMapsToFiniteLevel vk
  etRelLev : EtaleFlatnessRelationOfFiniteLevel vk
  normFin : NormalizationFinite vk
  kr : LocalizationHeightLeOneIsRankOne vk
  minimalPrimes_finite : ChartMinimalPrimesSpanFinite vk
  pit : PrincipalIdealTheoremAtPoint vk
  ht1Inter : PointEqInterHeightOneLocalizations vk
  domRk1 : DominatedByRankOneValuation vk
  dimV : DimensionFormulaVerticalPoint vk

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
