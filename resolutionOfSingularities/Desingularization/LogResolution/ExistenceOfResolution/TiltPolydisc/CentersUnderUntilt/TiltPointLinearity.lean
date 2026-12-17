import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.LocalizedReduction
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.ResidueSubalgebraInLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.MonomialUnitMultiple
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.NonvanishingCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTilt
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.TiltPointLinearity
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.valuation_of_isUnit (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {o : O} (h : IsUnit o) : V.v o = 1 := by
  obtain ⟨c, hc⟩ := h.exists_right_inv
  have e : V.v o * V.v c = 1 := by rw [← map_mul, hc, map_one]
  have h1 := V.le_one o
  have h2 := V.le_one c
  by_contra hne
  have hlt : V.v o < 1 := lt_of_le_of_ne h1 hne
  have : V.v o * V.v c < 1 := lt_of_le_of_lt (mul_le_of_le_one_right (by simp) h2) hlt
  exact absurd e (ne_of_lt this)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.isTiltPoint_comp (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S S' : Type u} [CommRing S] [CommRing S'] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') (τ : S' →+* O) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C' τ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C (τ.comp L.Φ) := by
  have hdom := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.isDomain V
  have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C (τ.comp L.Φ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C' τ * τ L.wπ := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer
    have := congrArg τ L.hπ
    simp only [map_prod, map_pow, map_mul] at this
    simpa only [RingHom.comp_apply] using this
  have hu : V.v (τ L.wπ) = 1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.valuation_of_isUnit V (L.wπ_unit.map τ)
  refine ⟨?_, ?_⟩
  · rw [e]; exact mul_ne_zero h.1 (L.wπ_unit.map τ).ne_zero
  · rw [e, map_mul, hu, mul_one]; exact h.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.chart_coord_ne_zero_of_isTiltPoint (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (τ : S' →+* O)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C' τ) (i : Fin n) (hi : i ∈ C'.xs) : τ (C'.coord i) ≠ 0 := by
  intro h0
  apply h.1
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0, zero_pow (by have := C'.α_pos i hi; omega)])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.monomial_ne_zero_of_isTiltPoint (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (τ : S' →+* O)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C' τ) (δ : Fin n → ℕ) (hδ : ∀ l, l ∉ C'.xs → δ l = 0) : τ (∏ l, C'.coord l ^ δ l) ≠ 0 := by
  have hdom := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.isDomain V
  rw [map_prod]
  refine Finset.prod_ne_zero_iff.2 fun l _ => ?_
  by_cases hl : l ∈ C'.xs
  · rw [map_pow]; exact pow_ne_zero _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.chart_coord_ne_zero_of_isTiltPoint V C' τ h l hl)
  · rw [hδ l hl, pow_zero, map_one]; exact one_ne_zero

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.base_compatible {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
    [Algebra kb O] (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (τ : D.S →+* O) :
    ∀ (a : kb) (s : D.S), Ideal.Quotient.mk _ s = D.algkb a → τ s = algebraMap kb O a := by
  intro a s hs
  obtain ⟨n, rfl⟩ := hkb a
  rw [map_natCast, ← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : D.S)})) n,
    Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hs
  obtain ⟨c, hc⟩ := hs
  have : s = n + c * p := by rw [hc]; ring
  rw [this, map_add, map_mul, map_natCast τ n, map_natCast τ p, map_natCast (algebraMap kb O) n, CharP.cast_eq_zero O p,
    mul_zero, add_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.tiltPoint_isLinearOverBase {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] [Algebra kb O] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a) (τQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) : τQ.IsLinearOverBase := by
  intro a h
  obtain ⟨n, rfl⟩ := hkb a
  have e : (⟨algebraMap kb Kb (n : kb), h⟩ : τQ.R) = (n : τQ.R) := Subtype.ext (by simp)
  rw [e, map_natCast, map_natCast, map_natCast]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.coord_ne_zero_of_regularParameters {S' : Type u} [CommRing S'] {n : ℕ} (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') {B : Type u} [CommRing B] [IsLocalRing B]
    [IsRegularLocalRing B] (β : S' →+* B)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun k : Fin C'.xs.card => β (C'.coord (C'.xs.orderEmbOfFin rfl k)))) :
    ∀ i ∈ C'.xs, β (C'.coord i) ≠ 0 := fun i hi => ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.coordinates_prime_and_coprime C' β h).1 i hi).ne_zero

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.TiltPointLinearity
