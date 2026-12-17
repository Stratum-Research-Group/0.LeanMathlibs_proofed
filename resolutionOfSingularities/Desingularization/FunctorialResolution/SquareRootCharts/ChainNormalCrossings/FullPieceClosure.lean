import Desingularization.FunctorialResolution.GroupoidQuotient.QuotientConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.JetCoversAndArcLifts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.JetTubes.JetSetup.FormalPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeChart.TubeCovers
import Desingularization.FunctorialResolution.JetTubes.SmoothCovers.AwayChartCover.FrameVariables
import Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.TubeChartProperties
import Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.TubeCharts.TubeChartBlowupNormalCrossings
import Desingularization.FunctorialResolution.VectorExtensionGroup.VectorExtensionGroup
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
namespace Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.FullPieceClosure
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

noncomputable section

def _root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.SncClosureOfFullPiece : Prop :=
  ∀ (k : Type u) [Field k] (A K : Type u) [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
    (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (q m : ℕ) [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)] (S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.IsRepresentation S.ρ)
    (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) (ι Λ : Type) [Fintype ι] [Fintype Λ] (Ach : ι → Subalgebra k S.AmbientFunctionField)
    (ci cj : Λ → ι) (hh : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ),
    _root_.Desingularization.FunctorialResolution.JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d →
    (∀ R, F.π R = _root_.Desingularization.LogRegularModels.spanIn R {S.ambientCoordinate (Sum.inr (Sum.inl ()))}) →
    (∀ hco : ∀ i v, S.ambientCoordinate v ∈ Ach i, S.TubeChartsMapSmoothly T6 Ach hco) →
    _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.TubeChartBlowupsHaveNormalCrossings S T6 Ach J k₀ d

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.snc_closure_of_full_piece : _root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.SncClosureOfFullPiece.{u} := by
  intro k _ A K _ _ _ _ Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d hP hπ hMap
  have hco := hP.2.2.2.2.1
  have hER := hP.2.2.2.2.2.1
  exact _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.tubeChartBlowups_normalCrossings S T6 Ach hco F hP.2.2.1 J hER.1.1 hER.2.2.2 hπ k₀ d hP.2.2.2.2.2.2.2.1
    hP.2.2.2.2.2.2.1 (hMap hco) (hP.2.2.2.2.2.2.2.2.2.2 hco)

end

end

end Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.FullPieceClosure
