import Desingularization.FunctorialResolution.JetTubes.JetSetup.SubchartProperties
import Desingularization.FunctorialResolution.FormalTubes.NormalCharts.FiniteTypeNormal
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra algebraTubeChartAlgebra algebraFrameChartAlgebra

theorem chart_finiteType : S.ChartFiniteType := by
  intro i j a' b' h₁ h₂ TA g Jm _ _
  have := S.perfectField
  have h0 := (FormalTubes.chartsFiniteTypeAndNormal k _ TA.fiberData _ TA.embeddingData S.tubeLevel S.innerBound S.M
    (TA.embeddingData.jacobianDet g Jm)).1
  have hT : (algebraMap k (S.TubeChartAlgebra TA g Jm)).FiniteType := by
    rw [← RingHom.finiteType_algebraMap] at h0
    convert h0 using 1
  have hC' : Algebra.FiniteType (S.TubeChartAlgebra TA g Jm) (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) :=
    inferInstance
  have hC := (RingHom.finiteType_algebraMap (A := S.TubeChartAlgebra TA g Jm)
    (B := MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm))).mpr hC'
  have hL' : Algebra.FiniteType (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (S.FrameChartAlgebra TA g Jm) :=
    IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (S.frameDeterminant (S.TubeChartAlgebra TA g Jm)))
      (S.FrameChartAlgebra TA g Jm)
  have hL := (RingHom.finiteType_algebraMap (A := MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm))
    (B := S.FrameChartAlgebra TA g Jm)).mpr hL'
  exact hL.comp (hC.comp hT)

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
