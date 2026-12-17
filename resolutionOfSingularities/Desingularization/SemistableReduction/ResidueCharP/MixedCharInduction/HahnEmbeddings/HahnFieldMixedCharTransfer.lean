import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.ResidueCharacteristic
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.HahnInductionDefs
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CharacteristicSplitting
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.MixedCharAmbientFields
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.MixedCharGround
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.ChartRingsInField.GroundProperties
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharHahnFields
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.LevelIdeals

theorem forallHahnEmbedding_of_forallMixedCharAmbientField {X : AmbientStatement.{u}} (h : ForallMixedCharAmbientField X) : ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun kk _ g κ _ _ _ _ p => X kk g (OfResidueField κ) p := by
  intro kk _ _ g _ κ _ _ _ _ _ p _ _ hrk hH
  obtain rfl := eq_parameters_p_of_charP kk κ p
  exact h kk g (TeichmullerSeries.Parameters.p κ) (TeichmullerSeries.Parameters.e κ) κ TeichmullerSeries.Parameters.e_pos hrk hH

theorem forallAmbientFieldOfMixedCharGround_of_forallHahnEmbedding {X : AmbientStatement.{u}} (h : ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun kk _ g κ _ _ _ _ p => X kk g (OfResidueField κ) p) : ForallAmbientFieldOfMixedCharGround X := by
  intro kk _ _ g p _ _ _ e κ _ _ _ _ _ _ _ _ he hrk hH
  let _ : TeichmullerSeries.Parameters κ := TeichmullerSeries.Parameters.mkOfPos p e he κ
  exact h kk g κ p hrk hH

theorem hahnField_isUniversalDomain : HahnFieldIsUniversalDomain.{u} := forallHahnEmbedding_of_forallMixedCharAmbientField Desingularization.SemistableReduction.LevelIdeals.MixedCharHahnEmbedding.mixedCharAmbientFields_satisfyAxioms

abbrev DivisionPropertyOnHahnField : Prop := ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (OfResidueField κ) (normValuation _)

theorem divisionProperty_hahnField : DivisionPropertyOnHahnField.{u} := by
  intro kk _ _ g _ κ _ _ _ _ _ p _ _ hrk hH
  exact Desingularization.SemistableReduction.LevelIdeals.divisorOfMonomialIsMonomial_of_isAmbientFieldOfGround g (OfResidueField κ) (hahnField_isUniversalDomain kk g κ p hrk hH) MixedCharGround.openE

theorem corankInductionStepAtMixedCharGrounds_of_inductionStepHahn (h : Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.InductionStepHahn.{u}) : CorankInductionStepAtMixedCharGrounds.{u} :=
  forallAmbientFieldOfMixedCharGround_of_forallHahnEmbedding (X := fun _ _ g Ω _ _ _ _ => CorankInductionStep g.Eb Ω) h

end Desingularization.SemistableReduction.MixedCharHahnFields
