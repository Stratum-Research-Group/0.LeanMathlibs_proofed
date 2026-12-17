import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.EtaleCoordinateMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PairRingMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.Perturbations
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ChartCoordinates
open MvPolynomial

universe u

section

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (γ : Fin n → ℕ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.chartCoordHom_X (i : Fin n) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap (p := p) C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (X i)) = Ideal.Quotient.mk _ (C.coord i) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.chartCoordHom_monomial : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap (p := p) C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.monomialInt γ)) = Ideal.Quotient.mk _ (∏ l, C.coord l ^ γ l) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap_up_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.monomialInt, map_prod]
  simp only [map_pow]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.chartCoordHom_scaledMonomial (i : Fin n) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap (p := p) C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.scaledMonomialInt C.xs γ i)) = Ideal.Quotient.mk _ (C.logCoordOrOne i * ∏ l, C.coord l ^ γ l) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap_up_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.scaledMonomialInt, map_mul]
  congr 1
  congr 1
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.selectedVariableInt, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne]
    split_ifs <;> simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.coord]
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.monomialInt, map_prod]
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.coord]

section
variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.valuation_one_add_of_lt_one (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {y : O} (hy : V.v y < 1) : V.v (1 + y) = 1 := by
  rw [Valuation.map_add_eq_of_lt_left (v := V.v) (by rwa [map_one]), map_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.valuation_ne_zero (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {x : O} (hx : x ≠ 0) : V.v x ≠ 0 := fun h => hx (V.eq_zero x h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.chartCoord_ne_zero (τ : S →+* O) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ ≠ 0) (i : Fin n) (hi : i ∈ C.xs) : τ (C.coord i) ≠ 0 := by
  intro h0
  apply h
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [h0, zero_pow]
  exact Nat.one_le_iff_ne_zero.1 (C.α_pos i hi)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.chartUnit_ne_zero (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (τ : S →+* O) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ ≠ 0) (i : Fin n) : τ (C.logCoordOrOne i) ≠ 0 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne]
  split_ifs with hi
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.chartCoord_ne_zero C τ h i hi
  · rw [map_one]
    intro h1
    have := congrArg V.v h1
    rw [map_one, map_zero] at this
    exact one_ne_zero this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.isTiltPoint_of_mem_ball (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (τ₁ τ₂ : S →+* O) (c : Fin n → O) (hc : ∀ i, V.v (c i) < 1)
    (hrel : ∀ i, τ₂ (C.coord i) = τ₁ (C.coord i) + τ₁ (C.logCoordOrOne i * ∏ l, C.coord l ^ γ l) * c i)
    (h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ₁ ≠ 0) (h1 : V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ₁) < 1) (hg : τ₁ (∏ l, C.coord l ^ γ l) ≠ 0) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C τ₁ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C τ₂ ∧ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V C τ₁ τ₂ : ℝ) < V.v (∏ l, τ₁ (C.coord l) ^ γ l) := by
  have hv : V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ₂) = V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ₁) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer, map_prod, map_prod]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [map_pow, map_pow]
    by_cases hi : i ∈ C.xs
    · rw [hrel i, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, if_pos hi,
        show τ₁ (C.coord i) + τ₁ (C.coord i) * τ₁ (∏ l, C.coord l ^ γ l) * c i =
          τ₁ (C.coord i) * (1 + τ₁ (∏ l, C.coord l ^ γ l) * c i) by ring, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.valuation_one_add_of_lt_one V, mul_one]
      rw [map_mul]
      calc V.v (τ₁ (∏ l, C.coord l ^ γ l)) * V.v (c i) ≤ 1 * V.v (c i) := mul_le_mul_left (V.le_one _) _
        _ = V.v (c i) := one_mul _
        _ < 1 := hc i
    · rw [C.α_zero i hi, pow_zero, pow_zero]
  refine ⟨⟨h0, h1⟩, ⟨fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.valuation_ne_zero V h0 (by rw [← hv, h, map_zero]), by rwa [hv]⟩, ?_⟩
  have hgv : 0 < V.v (τ₁ (∏ l, C.coord l ^ γ l)) := pos_iff_ne_zero.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.valuation_ne_zero V hg)
  rw [show (∏ l, τ₁ (C.coord l) ^ γ l) = τ₁ (∏ l, C.coord l ^ γ l) by simp [map_prod], NNReal.coe_lt_coe]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist, Finset.sup_lt_iff hgv]
  intro i _
  rw [hrel i, add_sub_cancel_left, map_mul, map_mul, map_mul]
  have hn : V.v (τ₁ (C.logCoordOrOne i)) ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.valuation_ne_zero V (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.chartUnit_ne_zero C V τ₁ h0 i)
  rw [mul_assoc, mul_div_cancel_left₀ _ hn]
  calc V.v (τ₁ (∏ l, C.coord l ^ γ l)) * V.v (c i) < V.v (τ₁ (∏ l, C.coord l ^ γ l)) * 1 :=
        mul_lt_mul_of_pos_left (hc i) hgv
    _ = _ := mul_one _

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ChartCoordinates
