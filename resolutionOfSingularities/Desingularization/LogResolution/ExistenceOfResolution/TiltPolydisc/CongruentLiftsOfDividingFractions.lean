import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.DistancePreservation
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.LiftsAgreeOnImage
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.TiltLiftsAgree
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartPresentations
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CongruentLiftsOfDividingFractions
section
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltCongrLiftsOfDividingFractions (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S S' : Type u) [CommRing S] [CommRing S'] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LiftsAgreeOnTiltOrUntiltChart V n S S' := by
  intro hAC C_o C_s C'_o C'_s L_o L_s Del μ hΦ hch hJ hN hbir j₁ j₂ τ₁ τ₂ h₁ h₂ hD hsp hag
  have hTo : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.IsJacobianDeterminant V L_o Del := hJ C_o C'_o L_o (Or.inl ⟨rfl, rfl, HEq.rfl⟩)
  have hTs : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.IsJacobianDeterminant V L_s Del := hJ C_s C'_s L_s (Or.inr ⟨rfl, rfl, HEq.rfl⟩)
  have hNo : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.JacobianNormEqMonomial V C'_o Del μ := hN C'_o (Or.inl rfl)
  have hNs : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.JacobianNormEqMonomial V C'_s Del μ := hN C'_s (Or.inr rfl)
  have hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.IsBirationalModEquation L_s := fun s' => by
    obtain ⟨s, s₁, w, M, h1, h2⟩ := hbir s'
    refine ⟨L_s.Φ s₁, s, s₁, 0, M, w, h1, ?_, ?_⟩
    · rw [pow_zero, one_mul, sub_self]
      exact Ideal.zero_mem _
    · rw [pow_zero, one_mul]
      exact h2
  rcases hch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.tilt_lifts_agree_of_agree_on_image V hAC C_s C'_s L_o L_s Del μ hΦ hTo hTs hNo hNs hb j₁ j₂ τ₁ τ₂ h₁ h₂ hD hsp hag
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.lifts_agree_of_agree_on_image V hAC C_o C'_o L_o L_s Del μ hΦ hTo hTs hNo hNs hb j₁ j₂ τ₁ τ₂ h₁ h₂ hD hsp hag

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CongruentLiftsOfDividingFractions
