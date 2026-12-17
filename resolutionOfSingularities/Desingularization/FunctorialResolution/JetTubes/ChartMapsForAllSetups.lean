import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartMapsFromComponents
import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartAgreement
import Desingularization.FunctorialResolution.JetTubes.JetSetup.HypothesisStructures
import Desingularization.FunctorialResolution.JetTubes.JetSetup.SmoothCharts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.SmoothChartAtParameter
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

def InjectivityPropertyForAll : Prop :=
  ∀ {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
    {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m), S.CoordinateMapInjective

def PointPropertyForAll : Prop :=
  ∀ {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
    {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m), S.PointExtensionsMatchCoordinates

def ChartPropertyForAll : Prop :=
  ∀ {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
    {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m) (D : S.PatchAtlas), S.HasSmoothChartCover D

theorem chart_map_for_all (hPsi : InjectivityPropertyForAll.{u}) (hPt : PointPropertyForAll.{u}) (hCh : ChartPropertyForAll.{u}) :
    ∀ {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
      {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m) (T6 : S.TubeCover), S.ChartMapsForAllData T6 := by
  intro k _ A K _ _ _ _ Q q m _ S T6 D hG hF hC
  exact S.chart_map_of_components T6 D _ (hPsi S) (hPt S) S.chart_agreement (hCh S D)
    (S.smoothChartsExist_of_parameter S.exists_smooth_chart_at_parameter) hG hF hC

end Desingularization.FunctorialResolution.JetTubes
