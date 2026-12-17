import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.LogCoordinatesStandardEtale
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.LaurentMonomials
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.FramedSemistableRing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem AdjoinVariablesLocalization.exists_isTranslationBall_and_isStandardEtale (hA : CoeffSpanProperties vk) (hB : SpecLocalizationProperties vk) (hT : LogCharts.TaylorMapExistsUnique vk) (hS : LogCharts.LogCoordIsSeparatingTranscendenceBasis vk) (hGC : LogCharts.LogChartNearGoodPoint vk) :
    ∀ {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint vk K} (C : FramedSemistableRing η),
    (∃ q : PowerSeriesHom vk K C.CoordIndex, IsTranslationBall vk q C.coord C.isMultiplicative ∧ C.PreservesCoordinates q) ∧
    (∀ l, ∃ α : PowerSeriesHom vk K Unit, C.IsCoordinateTranslation l α ∧ C.PreservesCoordinates α) ∧
    ∃ A h, A.FG ∧ C.R ∈ spec A ∧ IsStandardEtale (insert C.complementaryCoord (Set.range C.coord)) C.coord A h ∧ IsUnitIn C.R h ∧ C.complementaryCoord ∈ A := by
  intro K _ _ η C
  obtain ⟨q, hq, hk⟩ := AdjoinVariablesLocalization.exists_isTranslationBall_of_forall_logCoordinates hA hT hS (SemistableChartLogCoordinates.exists_logCoordinates_of_numFrame_eq_zero vk) C
  have hrad : radical (AdjoinVariablesLocalization.toSemistable C).R (AdjoinVariablesLocalization.semistableBoundaryIdeal C (AdjoinVariablesLocalization.toSemistable C).R) =
      radical (AdjoinVariablesLocalization.toSemistable C).R {algebraMap k K (AdjoinVariablesLocalization.toSemistable C).ϖ * ∏ j, (AdjoinVariablesLocalization.toSemistable C).x' j} := by
    unfold AdjoinVariablesLocalization.semistableBoundaryIdeal radical span
    rw [Submodule.span_eq]
  obtain ⟨L, hr, hc, hd, hQ, he, hy, hW⟩ := SemistableChartLogCoordinates.exists_logCoordinates_of_numFrame_eq_zero vk (AdjoinVariablesLocalization.toSemistable C) _ rfl hrad
  exact ⟨⟨q, hq, hk⟩, fun l => AdjoinVariablesLocalization.exists_isCoordinateTranslation_of_isTranslationBall hA C q hq hk l, AdjoinVariablesLocalization.exists_isStandardEtale_of_logCoordinates hB hGC C L hQ hr hc hd he hy hW⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
