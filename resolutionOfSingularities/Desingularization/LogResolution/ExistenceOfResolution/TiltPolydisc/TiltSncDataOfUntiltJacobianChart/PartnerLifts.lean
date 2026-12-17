import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterMatchingConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterTransferToUntiltOfTubes
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PartnerPointConstruction.PartnerLiftsOfJacobian
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PartnerPointConstruction.ResidueCompatibility
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrincipalBoundaryCenterCondition
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RigidityCondition
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RigidityOverIntLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.ExistsPartnerLifts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.PartnerLifts
set_option synthInstance.maxHeartbeats 400000
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.exists_partner_lifts_of_rigid (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] (hRig : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LiftsModDistinguishedUnique V Λ) (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a) (hBk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb) (hVk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties kb)
    (hNk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties kb) (hTC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterLeIffTiltCenterLeOfPrincipalBoundary V Λ kb) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.ExistsPartnerLifts V Λ kb := by
  intro K Kb _ _ _ _ _ _ jj F Fb red D T Tb P τP R Rb S' _ C' L Lb A' σ' z δ f₀ Del μ hH _ ιK hιK Q τQ R' hCUQ hUC hRR'
  obtain ⟨hAC, hF1, hset, -, h1, -, h3⟩ := hH
  have hCU : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimes V Λ kb := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.centerTransferToUntilt_of_tubesChart_conditional V Λ kb hTC hF1
  obtain ⟨hpack, hJac, -, hDelμ, -, -, hnorms⟩ := h1
  obtain ⟨hpk, -⟩ := id hpack
  obtain ⟨hΦeq, -, -, -, -, hker, hι, -, -, -, hFFz, -, hNonU, -, -, -, -, -, -, ⟨hAR, -⟩, -⟩ := id hpk
  obtain ⟨-, w, hOver, hcent⟩ := hUC
  obtain ⟨j', τ₀', sQ, σQ, τ, hL', hD', hjΦ, hcQ, hτQ, hσΦ, hscσ, hdσ, hu, hσt⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PartnerPointConstruction.exists_partner_lifts_of_jacobian V hAC hRig D hset.1.2 C' L Lb hΦeq A' σ' hker hι z hFFz R R' hAR hRR' hNonU Del μ
      (hJac (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') Lb (Or.inr ⟨rfl, rfl, HEq.rfl⟩)) hDelμ
      (fun j₁ τ₁ hL hD => (hnorms (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') (Or.inr rfl) j₁ τ₁ hL hD).2) Q τQ hCUQ w hOver hcent
  have hQ' : D.IsChartTiltOf V τQ (σQ.comp L.Φ) := by rw [hΦeq, hσΦ]; exact hτQ
  exact ⟨j', τ₀', sQ, σQ, τ, hL', hD', hjΦ, hcQ, hτQ, hσΦ, hscσ, hdσ,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PartnerPointConstruction.partner_residue_compatible V hAC hF1 hkb hBk hVk hNk hCU F Fb red D T Tb P τP R Rb hset C' L Lb A' σ' z δ f₀ hpack h3
      ιK hιK σQ hσt hu τQ hQ'⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.exists_partner_lifts_of_localization (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] (M : Submonoid ℤ) [IsLocalization M Λ] (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a) (hBk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb)
    (hVk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties kb) (hNk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties kb) (hTC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterLeIffTiltCenterLeOfPrincipalBoundary V Λ kb) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.ExistsPartnerLifts V Λ kb :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.exists_partner_lifts_of_rigid V Λ kb (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.liftsModDistinguishedUnique_of_isLocalization V Λ M) hkb hBk hVk hNk hTC

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.PartnerLifts
