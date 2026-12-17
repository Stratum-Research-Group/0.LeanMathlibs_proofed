import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AdjoinParams
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamilyForHahnGround
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.UniversalHahnDomain
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FormalFlows
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CorankInductionReduction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.HahnInductionDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.StartOverField
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.BackwardStabilityDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.AdmissibleBaseHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.HenselizationImmediate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantSeparable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LargeAndComplete
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftRadiusAndMultiLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftAction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ChartPolynomialRing
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianAction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ThetaCoordinate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselizationImage
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftActionHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftActionLaws
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianActionSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussTupleMul
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftActionInverse
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.IsometricShiftAction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ParameterFamilyExtension
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.AdjoinParams
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.AdjoinTranscendenceDegree
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftInvariantParameterFamily
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ChartShiftFixingTranscendentals
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GradedClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open MvPolynomial
open IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianShiftAction
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.BoundaryResidueCoord
universe u

theorem existsChartShiftFixingTranscendentals_of_isLarge (hIsLargeAndComplete : IsLargeAndComplete.{u}) : ExistsChartShiftFixingTranscendentals.{u} := by
  intro kk _ _ gr _ κ _ _ _ _ _ p _ _ hrk hH K₀ jT T hK₀ hTG hT0 hBaseLocalUniformization K hKeq hValuedFunctionField hLocalUniformizationLarge hFull hPos
  have : IsAlgClosed (OfResidueField κ) := by
    first
      | exact Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ofResidueFieldIsAlgClosed κ
      | exact _root_.Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.hahnField_isAlgClosed κ
      | exact _root_.Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ofResidueFieldIsAlgClosed κ
  obtain ⟨hBig, -⟩ := hIsLargeAndComplete kk gr κ p hrk hH
  have : IsAlgClosed gr.Eb := hBig.ground.1
  have hg : ValuationCharts.GroundFields.IsGround gr.Eb (OfResidueField κ) (ValuationAtlases.normValuation (OfResidueField κ)) := hBig.ground
  have hw : HenselianValuations.IsAdmissibleBase gr.Eb (OfResidueField κ) (ValuationAtlases.normValuation (OfResidueField κ)) := Or.inr hBig.ground
  have hE0 : HasMonomialLocalUniformization (ValuationAtlases.normValuation (OfResidueField κ)) K₀ := by
    have := hBaseLocalUniformization K₀.val
    rwa [IntermediateField.fieldRange_val] at this
  obtain ⟨A, hA, -⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.exists_isAffineModel (w := ValuationAtlases.normValuation (OfResidueField κ)) K₀ hK₀ ∅ (by simp)
  obtain ⟨C₀, -, -⟩ := hE0 A hA ∅ (by simp)
  obtain ⟨C, -, hParamsMemChart⟩ := exists_chart_adjoinParams_of_isGaussTuple hw (HenselianValuations.HenselizationAndKrasner.abhyankarInequality hw) (ValuationCharts.GroundFields.ratRankResTrdegOfGaussExtension_of_isGround hg) (ValuationCharts.GroundFields.perronMultiplicative hg)
    ValuationCharts.GroundFields.chartExtendsSameResidue ValuationCharts.GroundFields.chartExtendsTranscendentalResidue K₀ C₀ jT T (fun i => ‖T i‖₊) hTG (fun i => by simpa using hT0 i)
  subst hKeq
  have hc0 : 0 < C.c := by
    have := hPos
    unfold HasPositiveCorank at this
    rw [← C.dim_eq, ← C.r_eq, ← C.s_eq] at this
    have : C.r + C.s < C.r + C.c + C.s := by exact_mod_cast this
    omega
  refine ⟨C, ⟨0, hc0⟩, fun P Q b hP hb hsh hsg i f hf => ?_⟩
  obtain ⟨hz, h⟩ := eq_of_mem_adjoin_of_eqOn P Q (S := Set.range C.x ∪ Set.range C.W) (by
    rintro _ (⟨l, rfl⟩ | ⟨l, rfl⟩)
    · refine ⟨C.mem_field_of_mem_ring (C.x_mem l).1, ?_⟩
      have := hsh.2 (Sum.inl l) ⟨C.x l, C.mem_field_of_mem_ring (C.x_mem l).1⟩ rfl
      simpa using this
    · refine ⟨C.mem_field_of_mem_ring (C.W_mem l), ?_⟩
      have := hsh.2 (Sum.inr (Sum.inr l)) ⟨C.W l, C.mem_field_of_mem_ring (C.W_mem l)⟩ rfl
      simpa using this) (hParamsMemChart i)
  have e : f = ⟨T i, hz⟩ := Subtype.ext hf
  rw [e]
  exact h

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
