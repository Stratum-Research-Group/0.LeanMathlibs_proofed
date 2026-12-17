import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferAssembly.SncTransferAssembly
section
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferAssembly.snc_transfers_to_tilt_of_steps (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)] [Algebra kb O]
    (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart V Λ kb) (h3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator V Λ kb) (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue V Λ kb) (h45 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart V Λ kb) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransfersToTilt V Λ kb := by
  intro hAC hF1 K Kb _ _ _ _ _ _ jj F Fb red D T Tb P τP R Rb hH hS
  obtain ⟨S', _, C', L, Lb, A', σ', z, δ, f₀, Del, μ, h1'⟩ := h1 hAC hF1 K Kb jj F Fb red D T Tb P τP R Rb hH hS
  obtain ⟨S'', _, C'', L'', Lb'', A'', σ'', z'', δ'', f₀'', Del'', μ'', hS1, hS3⟩ :=
    h3 hAC hF1 K Kb jj F Fb red D T Tb P τP R Rb hH hS S' C' L Lb A' σ' z δ f₀ Del μ h1'
  exact h45 hAC hF1 K Kb jj F Fb red D T Tb P τP R Rb hH hS S'' C'' L'' Lb'' A'' σ'' z'' δ'' f₀'' Del'' μ'' hS1
    (h2 hAC hF1 K Kb jj F Fb red D T Tb P τP R Rb hH hS S'' C'' L'' Lb'' A'' σ'' z'' δ'' f₀'' Del'' μ'' hS1) hS3

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferAssembly.snc_transfers_to_untilt_of_steps (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)] [Algebra kb O]
    (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart V Λ kb) (h3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator V Λ kb) (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue V Λ kb) (h45 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart V Λ kb) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransfersToUntilt V Λ kb := by
  intro hAC hF1 K Kb _ _ _ _ _ _ jj F Fb red D T Tb P τP R Rb hH hS
  obtain ⟨S', _, C', L, Lb, A', σ', z, δ, f₀, Del, μ, h1'⟩ := h1 hAC hF1 K Kb jj F Fb red D T Tb P τP R Rb hH hS
  obtain ⟨S'', _, C'', L'', Lb'', A'', σ'', z'', δ'', f₀'', Del'', μ'', hS1, hS3⟩ :=
    h3 hAC hF1 K Kb jj F Fb red D T Tb P τP R Rb hH hS S' C' L Lb A' σ' z δ f₀ Del μ h1'
  exact h45 hAC hF1 K Kb jj F Fb red D T Tb P τP R Rb hH hS S'' C'' L'' Lb'' A'' σ'' z'' δ'' f₀'' Del'' μ'' hS1
    (h2 hAC hF1 K Kb jj F Fb red D T Tb P τP R Rb hH hS S'' C'' L'' Lb'' A'' σ'' z'' δ'' f₀'' Del'' μ'' hS1) hS3

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferAssembly.snc_transfer_to_tilt_given_eval_seminorm (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransfersToTilt V Λ kb) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferToTiltGivenEvalSeminorm V Λ kb := by
  intro hF1 hAC K Kb _ _ _ _ _ _ jj F Fb red D T Tb hι hιb hft hch hsub hchb hsubb hred hRC hπ hπb hMP P τP R Rb
    hC hU hT hS
  exact (hN hAC hF1 K Kb jj F Fb red D T Tb P τP R Rb
    ⟨hι, hιb, hft, hch, hsub, hchb, hsubb, hred, hRC, hπ, hπb, hMP, hC, hU, hT⟩ hS).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferAssembly.snc_transfer_to_untilt_given_eval_seminorm (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransfersToUntilt V Λ kb) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferToUntiltGivenEvalSeminorm V Λ kb := by
  intro hF1 hAC K Kb _ _ _ _ _ _ jj F Fb red D T Tb hι hιb hft hch hsub hchb hsubb hred hRC hπ hπb hMP P τP R Rb
    hC hU hT hS
  exact (hN hAC hF1 K Kb jj F Fb red D T Tb P τP R Rb
    ⟨hι, hιb, hft, hch, hsub, hchb, hsubb, hred, hRC, hπ, hπb, hMP, hC, hU, hT⟩ hS).1

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferAssembly.SncTransferAssembly
