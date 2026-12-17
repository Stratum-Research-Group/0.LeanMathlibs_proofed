import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.CentersUnderUntilt
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntegersLocalizedAtPrime.IntegersLocalizedAtPrime
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrimeResidueFieldRegularity.PrimeResidueFieldRegularity
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.JacobianChartSetting
import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.OverPerfectField.OverPerfectField
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrimeResidueFieldRegularity.UniquePrimeOver
section
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrimeResidueFieldRegularity.unique_prime_over (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ]
    [CharZero Λ] [Field kb] [PerfectField kb] [CharP kb p] [Algebra Λ (WittVector p O)] [Algebra kb O] (M : Submonoid ℤ)
    (hM : IsLocalization M Λ) (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.UniquePrimeOverMaximal V Λ kb := by
  intro K Kb _ _ _ _ _ _ jj F Fb red D T Tb P τP R Rb S' _ C' L Lb A' σ' z δ f₀ Del μ hH hzI
  have := hM
  have hTC := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntegersLocalizedAtPrime.boundary_tubes_chart_of_dvr V Λ kb M hM hkb hH.2.1
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.unique_point_over V Λ kb M hkb hTC (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.OverPerfectField.chartAxioms _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.OverPerfectField.varietyProperties _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.OverPerfectField.normalizedBlowupProperties _)
    K Kb jj F Fb red D T Tb P τP R Rb S' C' L Lb A' σ' z δ f₀ Del μ hH

end

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrimeResidueFieldRegularity.UniquePrimeOver
