import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartEquationNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartEquationNormSupplement
section

open NNReal

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section

end

section

variable {n : ℕ} {S : Type w} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNorm.chartDist_eq_of_sub_mem_span_equation (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j j' j'' : S →+* WittVector p O)
    (hs : Ideal.span {j'' (C.equation p)} = Ideal.span {j' (C.equation p)})
    (hm : ∀ s, j' s - j'' s ∈ Ideal.span {j' (C.equation p)}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j' = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j'' := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist
  congr 1
  funext i
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNorm.untiltNorm_eq_of_sub_mem_span V (x := j' (C.coord i) - j (C.coord i)) (y := j'' (C.coord i) - j (C.coord i))
    (by rw [sub_sub_sub_cancel_right]; exact hm _)]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNorm.untiltNorm_eq_of_span_eq V hs.symm, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNorm.untiltNorm_eq_of_span_eq V hs.symm]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartEquationNormLeDist_of_existsUniquePowerSeriesExtension {n : ℕ} {S : Type w} [CommRing S] {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}
    (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ExistsBallPointOfChartDistLtOne V n S) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltDistLeMulRadius V n) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.EquationEqDistinguishedPowerSeries V n S) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallPointIsLiftAndChartDistEqRadius V n S)
    (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ExistsUniquePowerSeriesExtension (p := p) (O := O) n S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNormLeDist V n S := by
  intro hAC C j j' τ₀ τ₀' hL hL' hSC hd
  obtain ⟨J, hJ⟩ := (hX C j).1
  obtain ⟨ε, ψ, hψ, hspan, hmod⟩ := hO hAC C j j' τ₀ τ₀' J hL hL' hJ hSC hd
  obtain ⟨h, hh⟩ := hP C j τ₀ J hL hJ
  have hCε := (hC C j τ₀ J ε ψ hL hJ hψ).2
  have hB1 := hB (∏ i, τ₀ i ^ C.α i) h ε ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNorm.constantCoeffAlgHom n) hL.2.2 hψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNorm.isOpenUnitBallPoint_constantCoeffAlgHom V n)
  rw [← hh] at hB1
  have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNorm.constantCoeffAlgHom n (J (C.equation p)) = j (C.equation p) := hJ.1 _
  rw [h0] at hB1
  have hd' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j' = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNorm.chartDist_eq_of_sub_mem_span_equation V C j j' (ψ.toRingHom.comp J) (by simpa using hspan)
      (fun s => by simpa using hmod s), hCε]
  rw [hd', _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNorm.untiltNorm_eq_of_span_eq V hspan.symm]
  exact hB1

end

end Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartEquationNormSupplement
