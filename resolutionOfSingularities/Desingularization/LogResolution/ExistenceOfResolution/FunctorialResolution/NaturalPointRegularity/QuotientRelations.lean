import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.ChartMapBirational
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.Defs
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.CancellationOfDvrs
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalPointRegularity.QuotientRelations
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S] {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalPointRegularity.map_eq_zero_of_mem_span_equation {F : Type u} [CommRing F] (T : S →+* F) (hT1 : T (C.equation p) = 0) {z : S}
    (hz : z ∈ Ideal.span {C.equation p}) : T z = 0 := by
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hz
  rw [map_mul, hT1, mul_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalPointRegularity.map_mul_eq_of_quotient_relation {F : Type u} [CommRing F] (T : S →+* F) (hT1 : T (C.equation p) = 0) (a c s : S)
    (h : Ideal.Quotient.mk (Ideal.span {C.equation p}) c * Ideal.Quotient.mk _ s = Ideal.Quotient.mk _ a) :
    T c * T s = T a := by
  have hmem : c * s - a ∈ Ideal.span {C.equation p} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, h, sub_self]
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalPointRegularity.map_eq_zero_of_mem_span_equation T hT1 hmem
  rw [map_sub, map_mul, sub_eq_zero] at h2
  exact h2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalPointRegularity.QuotientRelations
