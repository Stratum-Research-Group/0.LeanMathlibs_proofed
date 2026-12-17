import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.PartnerLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.ResidueMapSurjective
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.ResiduesAndSections
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.TiltResiduesAndSections
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.UntiltCenterIffTiltCenter
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondenceExistence.CoordinateCorrespondenceExistence
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrincipalBoundaryCenterCondition
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.ExistsPartnerLifts
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.JacobianChartSetting
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotientMap
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.NormalizedBlowupValuativeCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTilt
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.PartnerLink
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.centerCorrespondence_of_partnerLink (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb]
    [Algebra Λ (WittVector p O)] [Algebra kb O] (hPL : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.ExistsPartnerLifts V Λ kb) (hTC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterLeIffTiltCenterLeOfPrincipalBoundary V Λ kb)
    (hBΛ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hVΛ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties Λ) (hIΛ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties Λ) (hPΛ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties Λ) (hNΛ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalizedBlowupValuativeCriterion Λ)
    (hBk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb) (hVk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties kb) (hIk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties kb) (hPk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties kb) (hNk : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalizedBlowupValuativeCriterion kb)
    (hloc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.TiltCenterIsNormalLocal V Λ kb) (hin : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.TiltCenterEmbedsInLocalizedQuotient V Λ kb) (huo : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.UniquePrimeOverMaximal V Λ kb) (hemb : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.ExistsValuationEmbedding V Λ kb)
    (hfs : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.FractionFieldFiniteSeparable V Λ kb) (hone : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.EmbeddingOfLocalizedQuotientUnique V Λ kb) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondenceExistence.SameCenterIffTiltClose V Λ kb := by
  intro K Kb _ _ _ _ _ _ jj F Fb red D T Tb P τP R Rb S' _ C' L Lb A' σ' z δ f₀ Del μ hH _ ιK hιK Q τQ hCU
  have hAC := hH.1
  have hS := hH.2.2.1
  have hci := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltCenter_iff_tiltCenter V hTC hAC hBΛ hVΛ hIΛ hPΛ hNΛ hBk hVk hIk hPk hNk F Fb red D T Tb P τP R Rb hS Q τQ hCU
  have : IsDomain O := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.isDomain V
  obtain ⟨-, -, hRA, -, hsurj, -, -, hft, -, hpz, -, -, hNonU, -, -, -, -, -, -, ⟨hAR, -, -, -⟩, hz, hreg, -⟩ :=
    hH.2.2.2.2.1.1.1
  have := hreg
  have hdom : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) := _root_.IsRegularLocalRing.isDomain _
  obtain ⟨-, hbij, -, -, -, -, -, -, -, -, -, -, hPc, hPR, hPRb⟩ := hS
  have hDR : D.Rb ≤ Rb := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.le_of_mem_normalized_blowup hPRb.1
  obtain ⟨jP, σP, hidP, hnP, huP, hzP, hlP⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.exists_partner_lift V hPL hH hιK hPc hPR
  have hinK := hin K Kb jj F Fb red D T Tb P τP R Rb S' C' L Lb A' σ' z δ f₀ Del μ hH ιK hιK
  have hin' : ∀ x ∈ Rb, ∃ b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z, ιK x = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) b :=
    fun x hx => (hinK x hx).imp fun _ h => h.1
  have uc_of : ∀ X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfUntiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) (fun R'' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R'' (T : Set K))) X R →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf X R := by
    rintro X ⟨-, w, hw, hc⟩
    exact ⟨fun x hx => by rw [← hw.1]; exact hc.1 hx, fun f hf => by rw [← hw.2]; exact hc.2 f hf⟩
  have hPu := uc_of P hPR
  obtain ⟨-, wP, hwP, hcP⟩ := hPRb
  have hvP : ∀ x, x ∈ τP.R → x ∈ Rb → τP.seminorm x ≤ 1 := fun x _ hx => by rw [← hwP.2]; exact (hcP.2 x hx).1
  have hRbP : ∀ x ∈ Rb, x ∈ τP.R := fun x hx => by rw [← hwP.1]; exact hcP.1 hx
  constructor
  · rintro ⟨-, hQu, hres⟩
    have hQU2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfUntiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) (fun R'' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R'' (T : Set K))) Q R := by
      obtain ⟨w, hw⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.existsSeminormPointUnder Λ K p O V (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) Q
      exact ⟨hPR.1, w, hw, fun x hx => by rw [hw.1]; exact hQu.1 hx, fun f hf => by rw [hw.2]; exact hQu.2 f hf⟩
    obtain ⟨jQ, σQ, hidQ, hnQ, huQ, -, hlQ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.exists_partner_lift V hPL hH hιK hCU hQU2
    have hτQc := hci.1 hQU2
    refine ⟨hτQc, ?_⟩
    obtain ⟨wQ, hwQ, hcQ⟩ := hτQc
    have hvQ : ∀ x, x ∈ τQ.R → x ∈ Rb → τQ.seminorm x ≤ 1 := fun x _ hx => by rw [← hwQ.2]; exact (hcQ.2 x hx).1
    have hM := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.sections_close_of_residues_close V σ' hAR P Q hPu.1 hQu.1 hidP hidQ hnP hnQ hres
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.tiltResidues_close_of_sections_close V z hpz ιK Rb hin' τP τQ σP σQ hvP hvQ huQ hlP hlQ hM
  · rintro ⟨hτQc, hT⟩
    have hQU2 := hci.2 hτQc
    have hQu := uc_of Q hQU2
    obtain ⟨jQ, σQ, hidQ, hnQ, huQ, hzQ, hlQ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.exists_partner_lift V hPL hH hιK hCU hQU2
    obtain ⟨wQ, hwQ, hcQ⟩ := hτQc
    have hvQ : ∀ x, x ∈ τQ.R → x ∈ Rb → τQ.seminorm x ≤ 1 := fun x _ hx => by rw [← hwQ.2]; exact (hcQ.2 x hx).1
    have hRbQ : ∀ x ∈ Rb, x ∈ τQ.R := fun x hx => by rw [← hwQ.1]; exact hcQ.1 hx
    obtain ⟨i1, i2, i3, i4⟩ := hloc K Kb jj F Fb red D T Tb P τP R Rb S' C' L Lb A' σ' z δ f₀ Del μ hH
    obtain ⟨ιC, hιC⟩ := hemb K Kb jj F Fb red D T Tb P τP R Rb S' C' L Lb A' σ' z δ f₀ Del μ hH
    have hsurjB := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.residueMap_surjective V hAC D C' L z hpz Rb ιK hιK hinK
      (huo K Kb jj F Fb red D T Tb P τP R Rb S' C' L Lb A' σ' z δ f₀ Del μ hH ιK hιK) ιC hιC
      (hfs K Kb jj F Fb red D T Tb P τP R Rb S' C' L Lb A' σ' z δ f₀ Del μ hH ιK hιK)
      (hone K Kb jj F Fb red D T Tb P τP R Rb S' C' L Lb A' σ' z δ f₀ Del μ hH ιK hιK ιC) hbij hDR hft
    have hM := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.sections_close_of_tiltResidues_close V z hpz ιK Rb τP τQ σP σQ hRbP hRbQ hvP hvQ huP huQ hzP hzQ hlP hlQ hsurjB hT
    have hrep : ∀ f ∈ R, ∃ s m : S', V.v (σQ m) = 1 ∧ f * ((σ' m : A') : K) = ((σ' s : A') : K) := by
      intro f hf
      obtain ⟨s, m, hm, e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.exists_mul_eq_of_mem_localization hRA hsurj hNonU f hf
      exact ⟨s, m, huQ m hm, e⟩
    exact ⟨hPu, hQu, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.residues_close_of_sections_close V σ' hAR P Q hPu.1 hQu.1 hidP hidQ hnP hnQ hrep hM⟩

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.PartnerLink
