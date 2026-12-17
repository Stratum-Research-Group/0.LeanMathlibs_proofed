import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LogCoordinates
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IndexCastSuccEmbedding
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalProperties
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem levelTaylorMapRestrictsTaylorMap : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelTaylorMapRestrictsTaylorMap.{u} := by
  intro p _ kk _ _ _ g K _ _ L R C hF hV hP he ys hys Ws hWs tt htt hpt τ τf h0 hT h0f hTf x N hN
  have hsep := (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.logCoordSeparatingTranscendenceBasis kk L.formField L.uniformizerIdeal (L.comapSubalgebra R) hpt
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.verticalLevelLogCoord p L R C hF hV hP he ys hys Ws hWs tt htt)).2
  have hsupp : (N.support : Set (Fin (C.r + 1) ⊕ Fin C.c ⊕ Fin C.d)) ⊆
      Set.range (Desingularization.SemistableReduction.LevelSubrings.indexCastSuccEmbedding C.r C.c C.d) := by
    intro i hi
    refine Desingularization.SemistableReduction.LevelSubrings.mem_range_indexCastSuccEmbedding _ _ _ i ?_
    rintro rfl
    exact (Finsupp.mem_support_iff.1 (Finset.mem_coe.1 hi)) hN
  refine ⟨N.comapDomain (Desingularization.SemistableReduction.LevelSubrings.indexCastSuccEmbedding C.r C.c C.d) (Desingularization.SemistableReduction.LevelSubrings.indexCastSuccEmbedding C.r C.c C.d).injective.injOn, ?_⟩
  have key := Desingularization.SemistableReduction.LevelSubrings.embedding_coeff_embDomain_indexCastSuccEmbedding L (fun i => (C.e i : K)) (fun i => (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L C.e he i : L.formField))
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_levelCoordinates_castSucc L C.e he) L.ϖ
    (by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates_last]; exact L.embedding_formUniformizer_eq_uniformizer) C.y ys hys C.W Ws hWs hsep τ τf h0 hT.1 hT.2.1 hT.2.2
    h0f hTf.1 hTf.2.1 hTf.2.2 x
    (N.comapDomain (Desingularization.SemistableReduction.LevelSubrings.indexCastSuccEmbedding C.r C.c C.d) (Desingularization.SemistableReduction.LevelSubrings.indexCastSuccEmbedding C.r C.c C.d).injective.injOn)
  rwa [Finsupp.embDomain_comapDomain hsupp] at key

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
