import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue.BirationalPresentation
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue.SeparableResidueOfJacobianChart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltResidueSeparability
section
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untilt_jacobian_chart_has_separable_residue (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] (M0 : Submonoid ℤ) [IsLocalization M0 Λ] : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue V Λ kb := by
  intro hAC _ K Kb _ _ _ _ _ _ jj F Fb red D T Tb P τP R Rb hS _ S' _ C' L Lb A' σ' z δ f₀ Del μ h1
  have hdom : IsDomain (D.S ⧸ Ideal.span {(p : D.S)}) :=
    (RingEquiv.ofBijective D.ιb hS.2.1).symm.toMulEquiv.isDomain
  refine ⟨?_, ?_⟩
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue.tilt_lifts_agree V hAC D T R C' L Lb A' σ' z δ f₀ Del μ h1
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue.residue_separable_of_jacobian_chart V M0 D T R C' L Lb A' σ' z δ f₀ Del μ h1 hS.2.2.1 hdom

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltResidueSeparability
