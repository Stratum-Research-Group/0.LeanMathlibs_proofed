import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.EtalePushforward
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.LiftConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.RingNorms
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.same_untilt_point_of_log_chart_hom {n n' : ℕ} {S S' : Type u} [CommRing S] [CommRing S'] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S')
    (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') (j : S →+* WittVector p O) (j' : S' →+* WittVector p O) (ξ : WittVector p O)
    (hj : Ideal.span {j (C.equation p)} = Ideal.span {ξ}) (hj' : Ideal.span {j' (C'.equation p)} = Ideal.span {ξ})
    (hmod : ∀ s, Ideal.Quotient.mk (Ideal.span {ξ}) (j' (Φ.Φ s)) = Ideal.Quotient.mk (Ideal.span {ξ}) (j s)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.SameDomain C j (j'.comp Φ.Φ) := by
  refine ⟨?_, fun s => ?_⟩
  · rw [RingHom.comp_apply, Φ.map_relation, map_mul, Ideal.span_singleton_mul_left_unit (Φ.v_unit.map j'), hj, hj']
  · rw [hj, RingHom.comp_apply, ← Ideal.Quotient.eq]
    exact (hmod s).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.untiltRingNorm_eq_quotientUntiltNorm (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ x = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp ξ x := by
  conv_rhs => rw [← Function.surjInv_eq Ideal.Quotient.mk_surjective x]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk]
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.RingNorms
