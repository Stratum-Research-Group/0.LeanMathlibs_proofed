import Desingularization.SemistableReduction.PolydiscInvariance.StandardEtalePresentation
import Desingularization.SemistableReduction.PolydiscInvariance.LaurentMonomials
import Desingularization.SemistableReduction.PolydiscInvariance.LogCoordinateSystemExistence
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k]

lemma LocalRingAtCenter.radical_boundaryIdeal {K : Type u} [Field K] [Algebra k K] {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η) :
    Desingularization.LogRegularModels.radical C.R (LocalRingAtCenter.boundaryIdeal C C.R) = Desingularization.LogRegularModels.radical C.R {∏ i, C.x i} := by
  unfold LocalRingAtCenter.boundaryIdeal Desingularization.LogRegularModels.radical Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_eq]

theorem LocalRingAtCenter.exists_isCoordinateBall_and_isStandardEtale (hA : CoeffSpanProperties k) (hB : SubalgebraSpectrumProperties k) (hT : LogCharts.ExistsUniqueTaylorMapAtPoint k) (hS : LogCharts.LogCoordSeparatingTranscendenceBasis k) (hGC : LogCharts.ExistsLogChartNearPoint k) :
    ∀ {K : Type u} [Field K] [Algebra k K] {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η),
    (∃ q : SeriesAlgHom k K C.CoordinateIndex, IsCoordinateBall k q C.coord C.isMonomialIndex ∧ C.PreservesChart q) ∧
    (∀ l, ∃ α : SeriesAlgHom k K Unit, C.IsCoordinateTranslation l α ∧ C.PreservesChart α) ∧
    ∃ A h, A.FG ∧ C.R ∈ Desingularization.LogRegularModels.spec A ∧ IsStandardEtale C.coord A h ∧ Desingularization.LogRegularModels.IsUnitIn C.R h := by
  intro K _ _ η C
  obtain ⟨L, hr, hc, hd, hQ, he, hy, hW⟩ :=
    RegularChartLogCoordCorrespondence.exists_logCoordinates_of_radical_eq (k := k) C (LocalRingAtCenter.boundaryIdeal C C.R) (LocalRingAtCenter.radical_boundaryIdeal k C)
  obtain ⟨q, hq, hk⟩ := LocalRingAtCenter.exists_isCoordinateBall_of_logCoordinates hT hS C L hr hc hd he hy hW
  refine ⟨⟨q, hq, hk⟩, fun l => LocalRingAtCenter.exists_isCoordinateTranslation_of_isCoordinateBall hA C q hq hk l, ?_⟩
  exact LocalRingAtCenter.exists_isStandardEtale_of_logCoordinates hB hGC C L hQ hr hc hd he hy hW

end Desingularization.SemistableReduction.CubeTranslations
