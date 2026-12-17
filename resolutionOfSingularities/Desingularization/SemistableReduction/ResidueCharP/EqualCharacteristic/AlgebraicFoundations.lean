import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ChartAlgebraHypotheses
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.FrameSpaceModel
open MvPowerSeries
namespace Desingularization.SemistableReduction.RankOneValuations.RankOneValuations
open Desingularization.SemistableReduction.FiniteNormalization Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

structure AlgebraicFoundations : Prop where
  coh : LocalSubalgebras.IsCoherentAtChartsAndPoints vk
  complementOfOpenIsZeroLocus : ComplementOfOpenIsZeroLocus vk
  coefFG : CoeffSpanFGOfFiniteLevel vk
  move_power_series : MoveOfLevelMapsToFiniteLevel vk
  etRelLev : EtaleFlatnessRelationOfFiniteLevel vk
  kr : LocalizationHeightLeOneIsRankOne vk
  minimalPrimes_finite : ChartMinimalPrimesSpanFinite vk
  pit : PrincipalIdealTheoremAtPoint vk
  ht1Inter : PointEqInterHeightOneLocalizations vk
  dimV : DimensionFormulaVerticalPoint vk

def ExistsRankOneValuationRingDominating (K : Type u) [Field K] [Algebra k K] : Prop :=
  ∀ {R O : Subalgebra vk.integer K} {S : Set K}, IsPoint R → R ≠ ⊤ → IsValuationSubalgebra O →
    Dominates O R → S.Finite → S ⊆ nonunitsIn O → ∃ O', IsValuationSubalgebra O' ∧ IsRankOneValuation O' ∧ Dominates O' R ∧ S ⊆ nonunitsIn O'
end Desingularization.SemistableReduction.RankOneValuations.RankOneValuations
