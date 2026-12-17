import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MovesAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TeichmullerUntiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.TeichmullerCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NearIffReductionEq

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable (V : PerfectCompleteValuation p O)

variable {n : ℕ} {S : Type w} [CommRing S]

theorem exists_map_definingEquation_eq_sub (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O) {τ₀ : Fin n → O}
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀) :
    ∃ W : WittVector p O, j (C.definingEquation p) = (p : WittVector p O) -
      WittVector.teichmuller p (∏ i, τ₀ i ^ C.α i) * W := by
  obtain ⟨W, -, hW⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.CoordinatePowerUnits.exists_isUnit_prod_coord_pow_eq_teichmuller_mul hL
  refine ⟨W * j C.g, ?_⟩
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.definingEquation, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, map_sub, map_mul, map_natCast, hW, mul_assoc]

theorem constantCoeff_map_definingEquation_mem_span (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O) {τ₀ : Fin n → O}
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀) {c : O}
    (hc : V.v (∏ i, τ₀ i ^ C.α i) ≤ V.v c) :
    WittVector.constantCoeff (j (C.definingEquation p)) ∈ Ideal.span {c} := by
  obtain ⟨W, hW⟩ := exists_map_definingEquation_eq_sub V C j hL
  obtain ⟨e, he⟩ := V.dvd_of_le _ _ hc
  rw [hW, map_sub, PowerSeriesReductionMap.constantCoeff_p_eq_zero, map_mul, PowerSeriesReductionMap.constantCoeff_teichmuller, he]
  refine Ideal.sub_mem _ (Ideal.zero_mem _) ?_
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self c))

theorem p_mem_span_teichmuller_definingEquation (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O) {τ₀ : Fin n → O}
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀) {c : O}
    (hc : V.v (∏ i, τ₀ i ^ C.α i) ≤ V.v c) :
    (p : WittVector p O) ∈ Ideal.span ({WittVector.teichmuller p c, j (C.definingEquation p)} :
      Set (WittVector p O)) := by
  obtain ⟨W, hW⟩ := exists_map_definingEquation_eq_sub V C j hL
  obtain ⟨e, he⟩ := V.dvd_of_le _ _ hc
  have h : (p : WittVector p O) =
      (WittVector.teichmuller p e * W) * WittVector.teichmuller p c + 1 * j (C.definingEquation p) := by
    rw [hW, he, map_mul]; ring
  rw [h]
  exact Ideal.mem_span_pair.2 ⟨_, _, rfl⟩

theorem untiltNorm_map_coord (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O) {τ₀ : Fin n → O}
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀) {ξ : WittVector p O}
    (hξ : IsDistinguished V ξ) {i : Fin n} (hi : i ∈ C.xs) : untiltNorm V ξ (j (C.coord i)) = V.v (τ₀ i) := by
  obtain ⟨w, hw, he⟩ := hL.1 i hi
  obtain ⟨hTm, hMul, -, -, -, -, -, -, -, hU, -⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  rw [he, hMul, hTm, hU w hw, mul_one]

theorem ne_zero_of_mem_logCoords (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {j : S →+* WittVector p O} {τ₀ : Fin n → O}
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀) {i : Fin n}
    (hi : i ∈ C.xs) : τ₀ i ≠ 0 := by
  intro h
  apply hL.2.1
  have hα := C.α_pos i hi
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h, zero_pow (by omega)])

theorem v_prod_pow_exponent_eq_of_isAdmissible (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {τ₀ τ₀' ξ : Fin n → O} (h : IsAdmissible V C τ₀ ξ)
    (h' : IsAdmissible V C τ₀' ξ) :
    V.v (∏ i, τ₀' i ^ C.α i) = V.v (∏ i, τ₀ i ^ C.α i) := by
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [map_pow, map_pow]
  by_cases hi : i ∈ C.xs
  · rw [← h i hi, ← h' i hi]
  · rw [C.α_zero i hi, pow_zero, pow_zero]

theorem exists_isUnit_map_coord_eq_and_sub_eq (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {j j' : S →+* WittVector p O}
    {τ₀ τ₀' : Fin n → O} (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀)
    (hL' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j' τ₀') {i : Fin n} (hi : i ∈ C.xs)
    (hv : V.v (τ₀' i) = V.v (τ₀ i)) :
    ∃ w D : WittVector p O, IsUnit w ∧ j (C.coord i) = WittVector.teichmuller p (τ₀ i) * w ∧
      j' (C.coord i) - j (C.coord i) = WittVector.teichmuller p (τ₀ i) * D := by
  obtain ⟨w, hw, he⟩ := hL.1 i hi
  obtain ⟨w', -, he'⟩ := hL'.1 i hi
  obtain ⟨u, hu⟩ := V.dvd_of_le _ _ hv.le
  refine ⟨w, WittVector.teichmuller p u * w' - w, hw, he, ?_⟩
  rw [he, he', hu, map_mul]
  ring

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NearIffReductionEq
