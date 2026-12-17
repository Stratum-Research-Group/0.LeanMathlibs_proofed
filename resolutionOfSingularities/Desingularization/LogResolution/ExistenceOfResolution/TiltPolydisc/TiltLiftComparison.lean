import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryValuationConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistenceOfChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.FirstDescentCondition
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.PullbackProper
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.ResidueSubalgebraFactor
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.TiltMaximumBound
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltLiftComparison
section
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltLiftComparison_of_chartStep (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] (hCS : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation V Λ kb)
    (hJO : ∀ (n : ℕ) (S S' : Type u) [CommRing S] [CommRing S'], _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsJacobianDifferentialRelation V n S S')
    (hIk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties kb) (hPk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties kb) (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties kb) (hVT : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion (k := kb))
    (hkbU : ∀ f g : kb →+* O, f = g) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart V Λ kb := by
  intro hAC hF1 K Kb _ _ _ _ _ _ jj F Fb red D T Tb P τP R Rb hS hsnc
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.one_notMem_pullback V hIk hPk F Fb red D T Tb P τP R Rb hS
  obtain ⟨hι, hιb, hft, hRc, hRX, hRbc, hRbX, hred, hRC, hπR, hπRb, hMP, -, -, hTC⟩ := hS
  obtain ⟨S', _, C', L, Lb, A', σ', z, δ, f₀, hP⟩ := hCS hAC K Kb jj F Fb red D T Tb hι hιb hft hRc hRX hRbc
    hRbX hred hRC hπR hπRb hMP τP Rb hTC hsnc h1
  obtain ⟨Del, M, hJ, hM1, hM2⟩ := hJO D.n D.S S' D.C C' L Lb hP.1.1
  obtain ⟨-, hTb, -, -, -, -, -, r₀, γ, I, hr₀, hα, -, -, hconst⟩ := hMP
  have hb := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.tiltMax_bound V hAC hkbU D Tb hTb γ I hconst hιb Rb C' L Lb A' σ' z δ f₀ hP.1 Del
    (fun j' τ' J' E hl hg hE hEq =>
      hJ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') Lb (Or.inr ⟨rfl, rfl, HEq.rfl⟩) j' τ' J' E hl hg hE hEq)
  obtain ⟨μ, h0, u0, hh0, hu0, hdp, hμ0, h2, h3⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.residueSubalgebra_factor V hAC hF1 hV hVT D Tb Rb C' L Lb A' σ' z δ f₀ hP Del r₀ γ I hr₀ hα hb
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.firstDescentCondition_of_factor V D Tb Rb C' L Lb A' σ' z δ f₀ hP Del M hJ hM1 hM2 μ h0 u0 hh0 hu0 hdp hμ0 h2 h3

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltLiftComparison
