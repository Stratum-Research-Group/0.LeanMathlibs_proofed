import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.PartnerLink
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondenceExistence.CoordinateCorrespondenceExistence
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrincipalBoundaryCenterCondition
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.CenterNormalLocal
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.ExistsPartnerLifts
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.FractionFieldSeparable
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.JacobianChartSetting
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotientEmbeddingUnique
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.ValuationEmbedding
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.NormalizedBlowupCenter
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.SeminormCenteredWithBoundaryNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOverSeminormSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.TiltPointOfSeminorm
section
section
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.centerCorrespondence_of_tiltPointOfSeminorm (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb]
    [Algebra Λ (WittVector p O)] [Algebra kb O] (hPL : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.ExistsPartnerLifts V Λ kb) (hTC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterLeIffTiltCenterLeOfPrincipalBoundary V Λ kb)
    (hBΛ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hVΛ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties Λ) (hIΛ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties Λ) (hPΛ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties Λ) (hNbΛ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties Λ)
    (hBk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb) (hVk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties kb) (hIk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties kb) (hPk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties kb) (hNbk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties kb)
    (hPA : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsSeminormCentredWithBoundaryNorm kb) (hTP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm V kb)
    (hkb : ∀ (Kb : Type u) [Field Kb] [Algebra kb Kb] (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm kb Kb) (a : kb),
      w.v (algebraMap kb Kb a) = (V.v (algebraMap kb O a) : ℝ))
    (hin : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.TiltCenterEmbedsInLocalizedQuotient V Λ kb) (huo : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.UniquePrimeOverMaximal V Λ kb) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondenceExistence.SameCenterIffTiltClose V Λ kb := by
  have hNCΛ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.normalizedBlowupValuativeCriterion_of_properties Λ hBΛ hVΛ hNbΛ hPΛ
  have hNCk := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.normalizedBlowupValuativeCriterion_of_properties kb hBk hVk hNbk hPk
  have hRb := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.tilt_center_normal_local V Λ kb hBk hVk hNbk
  have hEmb := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.exists_valuation_embedding V Λ kb hBk hVk hNbk hPA hTP hkb
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.centerCorrespondence_of_partnerLink V Λ kb hPL hTC hBΛ hVΛ hIΛ hPΛ hNCΛ
    hBk hVk hIk hPk hNCk hRb hin huo hEmb (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.fraction_field_finite_separable V Λ kb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.embedding_of_localized_quotient_unique V Λ kb)

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.TiltPointOfSeminorm
