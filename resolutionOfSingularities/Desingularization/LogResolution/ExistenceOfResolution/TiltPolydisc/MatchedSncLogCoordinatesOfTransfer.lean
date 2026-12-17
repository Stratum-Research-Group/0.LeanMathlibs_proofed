import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MatchedSncLogCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.NormalizedBlowupPullback
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.LogCoordinatesOfMonomialGenerator
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MatchedSncLogCoordinatesOfTransfer
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.matched_snc_log_coordinates_of_snc_transfer (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransfersToTilt V Λ kb) (hBL : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hIL : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties Λ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsMatchedSncLogCoordinatesGivenEvalSeminorm V Λ kb := by
  intro hF hAC K Kb _ _ _ _ _ _ jj F Fb red D T Tb hι hιb hft hCR hRX hCRb hRbX hred hRC hπR hπRb _ _ hMP P τP R Rb
    hCorr hUC hTC _ hsnc
  have eR := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.pullback_eq_on_normalized_blowup hBL hIL F.var F.idl hRX hπR hUC.1
  obtain ⟨-, ⟨i1, i2, s, x, xb, α, hreg, hregb, hx, hxb, hα, hπ0, hπb, hnorm⟩⟩ := hN hAC hF K Kb jj F Fb red D T Tb P τP
    R Rb ⟨hι, hιb, hft, hCR, hRX, hCRb, hRbX, hred, hRC, hπR, hπRb, hMP, hCorr, hUC, hTC⟩ ⟨hsnc, _, eR⟩
  obtain ⟨C, hCQ, hC, hCe⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogCoordinatesOfMonomialGenerator.exists_logCoordinates_of_monomial_generator (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) R s x α hx hα hπ0
  obtain ⟨Cb, hCbQ, hCb, hCbe⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogCoordinatesOfMonomialGenerator.exists_logCoordinates_of_monomial_generator (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback Fb.X Fb.π) Rb s xb α hxb hα hπb
  refine ⟨C, Cb, hC.trans hCb.symm, hCQ, hCbQ, ?_⟩
  intro P' τP' R' Rb' hc hu ht hle i
  rw [hCe, hCbe]
  have e : Fin.cast hCb (Fin.cast (hC.trans hCb.symm) i) = Fin.cast hC i := Fin.ext rfl
  rw [e]
  exact hnorm P' τP' R' Rb' hc hu ht hle _

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MatchedSncLogCoordinatesOfTransfer
