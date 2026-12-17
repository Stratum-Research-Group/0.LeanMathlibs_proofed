import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartTrdeg
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart.VerticalCoordinates
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
universe u

theorem logChartTrdegEq_of_specLocalization (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) : LogChartTrdegEq vk := by
  intro K _ _ π A r c d e Q y W a₀ hlc
  have hind := algebraicIndependent_of_logMonomialsLinearIndependent (k := k) e Q y W hlc.2.2.2.1
  have halg := isAlgebraic_adjoin_of_isLogChart π A e Q y W a₀ hlc
  have hTranscendenceBasis : IsTranscendenceBasis k (Sum.elim (fun i => (e i : K)) (Sum.elim y W)) :=
    hind.isTranscendenceBasis_iff_isAlgebraic.2 halg
  have h := hTranscendenceBasis.lift_cardinalMk_eq_trdeg
  simp only [Cardinal.mk_fintype, Cardinal.lift_natCast, Cardinal.lift_uzero] at h
  rw [← h, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    add_assoc]

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart.VerticalCoordinates
