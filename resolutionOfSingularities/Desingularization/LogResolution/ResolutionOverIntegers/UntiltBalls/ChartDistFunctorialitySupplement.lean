import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartUniquenessConditions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistFunctoriality
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartEquationNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartEquationNormSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHomSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltDistRadius
namespace Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistFunctorialitySupplement
section

open NNReal

universe u w w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDistFunctorial_of_logLiftFunctoriality {n n' : ℕ} {S : Type w} {S' : Type w'} [CommRing S] [CommRing S']
    {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftFunctoriality V n n' S S') (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ExistsBallPointOfChartDistLtOne V n' S')
    (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ExistsUniquePowerSeriesExtension (p := p) (O := O) n' S') (hXV : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ExistsUniquePowerSeriesExtension (p := p) (O := O) n S)
    (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallPointIsLiftAndChartDistEqRadius V n' S') : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistFunctoriality V n n' S S' := by
  intro hAC C C' L j' jQ τ' τQ hL' hLQ hSC hd
  refine ⟨fun s => hSC (L.Φ s), ?_⟩
  obtain ⟨J', hJ'⟩ := (hX C' j').1
  obtain ⟨J, hJ⟩ := (hXV C (j'.comp L.Φ)).1
  obtain ⟨ε, ψ, hψ, hspan, hmod⟩ := hO hAC C' j' jQ τ' τQ J' hL' hLQ hJ' hSC hd
  obtain ⟨-, E, hE0, hEt, -⟩ := hF C C' L j' τ' J' J hL' hJ' hJ
  have hrad : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C' j' jQ := by
    rw [← (hC C' j' τ' J' ε ψ hL' hJ' hψ).2]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNorm.chartDist_eq_of_sub_mem_span_equation V C' j' jQ (ψ.toRingHom.comp J') hspan hmod).symm
  have hξ : Ideal.span {(jQ.comp L.Φ) (C.equation p)} = Ideal.span {jQ (C'.equation p)} := by
    rw [RingHom.comp_apply, L.map_relation, map_mul]
    exact Ideal.span_singleton_mul_left_unit (L.v_unit.map jQ) _
  obtain ⟨c, hc, hcε⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallRadius.exists_valuation_eq_ballRadius V ε
  rw [← hrad, ← hc]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist
  apply Finset.sup_le
  intro i _
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNorm.untiltNorm_eq_of_span_eq V hξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNorm.untiltNorm_eq_of_span_eq V hξ]
  have hm : (jQ.comp L.Φ) (C.coord i) - (j'.comp L.Φ) (C.coord i) - j' (L.Φ (C.logCoordOrOne i)) * ψ (E i) ∈
      Ideal.span {jQ (C'.equation p)} := by
    have h1 := hmod (L.Φ (C.coord i))
    have h2 : ψ (J' (L.Φ (C.coord i))) = j' (L.Φ (C.coord i)) + j' (L.Φ (C.logCoordOrOne i)) * ψ (E i) := by
      rw [hEt i, map_add, map_mul, AlgHom.commutes, AlgHom.commutes]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
    rw [h2] at h1
    simp only [RingHom.comp_apply]
    convert h1 using 1
    ring
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNorm.untiltNorm_eq_of_sub_mem_span V hm]
  have hb := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallRadius.untiltNorm_mul_le V (jQ (C'.equation p)) (j' (L.Φ (C.logCoordOrOne i))) (ψ (E i)) c
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallRadius.mem_span_of_isOpenUnitBallPoint V (E i) (hE0 i) ε ψ hψ c hcε)
  exact div_le_of_le_mul₀ bot_le bot_le (by rw [mul_comm (V.v c)]; exact hb)

end

end Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistFunctorialitySupplement
