import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartMapProperties
import Desingularization.FunctorialResolution.JetTubes.JetSetup.IntegrallyClosedCharts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.CoordinateFieldMaps
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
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

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra algebraTubeChartAlgebra algebraFrameChartAlgebra

theorem chart_map_of_components (T6 : S.TubeCover) (D : S.PatchAtlas) (hco : ∀ i v, S.ambientCoordinate v ∈ D.affineChart i) (hPsi : S.CoordinateMapInjective)
    (hPt : S.PointExtensionsMatchCoordinates) (hAg : S.PointExtensionsAgree) (hCh : S.HasSmoothChartCover D) (hL : S.SmoothChartsExist) (hG : D.IsAdmissible) (hF : D.AllPatchesStandardOrTrivial)
    (hC : D.IsCovering) : S.TubeChartsMapSmoothly T6 D.affineChart hco := by
  intro i j a' b' hi hj h₁ h₂ TA g Jm hg B₁ toB2 vZ hnt
  have h0 := S.normalizedChart_isDomain_integrallyClosed TA g Jm (by exact hnt)
  refine ⟨h0.1, h0.2.1, h0.2.2, ?_⟩
  have hdom := h0.1
  have hP := hPsi TA g Jm hg hdom
  obtain ⟨hu, hinj⟩ := hP
  have hcov := hCh hL hG hF hC hi hj TA g Jm hg hu hinj
  obtain ⟨n, im, s, hs, hR, hspan, hsm⟩ := hcov
  refine ⟨⟨n, s, im, fun m' => S.subalgebraToLocalization TA g Jm hu hinj (D.affineChart (im m')) (hs m') (hR m'),
    hspan, ?_, hsm, ?_⟩, ?_⟩
  · intro m'
    have e1 := S.awayToFractionField_subalgebraToLocalization TA g Jm hu hinj (D.affineChart (im m')) (hs m') (hR m')
      ⟨S.ambientCoordinate (Sum.inr (Sum.inl ())), hco _ _⟩
    have e2 := S.coordinateFieldMap_coordinate TA g Jm hu hinj (Sum.inr (Sum.inl ()))
    have e3 := S.awayToFractionField_algebraMap TA g Jm (hs m') (S.tubeParameter TA g Jm)
    exact S.awayToFractionField_injective TA g Jm (hs m') (e1.trans (e2.trans e3.symm))
  · intro κ _ _ ξ _ _ m₁ m₂ hm₁ hm₂ v
    have e := hAg TA g Jm hu hinj κ ξ (D.affineChart (im m₁)) (D.affineChart (im m₂)) (hs m₁) (hs m₂) (hR m₁) (hR m₂)
      hm₁ hm₂ (S.ambientCoordinate v) (hco _ v) (hco _ v)
    exact e
  · intro κ _ _ _ ξ _ _ ξ₁ hb hgm hfp ha ht hx m' hm v
    have e := hPt TA g Jm hu hinj κ ξ ξ₁ hb hgm hfp ha ht hx (D.affineChart (im m')) (hs m') (hR m') hm v (hco _ v)
    exact e

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
