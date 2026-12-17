import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ConstantCoeffValuation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PolynomialCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PolynomialCorrespondence

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal

universe u w

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {n : ℕ} {S : Type w} [CommRing S] (V : PerfectCompleteValuation p O)

theorem max_untiltNorm_coord_sub_eq_max_valuation_coord_sub (hN : UntiltNormIsValuation V) {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j j' : S →+* WittVector p O}
    {τ₀ τ₀' : Fin n → O}
    {τ τ' : S →+* O} (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀) (hj' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j' τ₀')
    (hd : IsDistinguished V (j (C.definingEquation p)))
    (hd' : IsDistinguished V (j' (C.definingEquation p))) (hc : Corresponds V C j τ) (hc' : Corresponds V C j' τ')
    (H : ∀ i ∈ C.xs, V.v (τ' (C.coord i)) = V.v (τ (C.coord i))) (i : Fin n) :
    max (untiltNorm V (j' (C.definingEquation p)) (j' (C.coord i) - j (C.coord i))) (V.v (boundaryMonomialAt C τ) * V.v (τ (C.logFactor i))) =
      max (V.v (τ' (C.coord i) - τ (C.coord i))) (V.v (boundaryMonomialAt C τ) * V.v (τ (C.logFactor i))) := by
  have hE : V.v (boundaryMonomialAt C τ') = V.v (boundaryMonomialAt C τ) := by
    unfold boundaryMonomialAt; rw [map_prod, map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_pow, map_pow]
    by_cases hk : k ∈ C.xs
    · rw [H k hk]
    · rw [C.α_zero k hk, pow_zero, pow_zero]
  have hν : V.v (τ' (C.logFactor i)) = V.v (τ (C.logFactor i)) := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor; split_ifs with hi
    · exact H i hi
    · simp
  have hS := span_pair_eq_of_untiltNorm_le V hN hd hd' (boundaryMonomialAt C τ)
    (untiltNorm_definingEquation_le_of_corresponds V hN hc hd hj' (by rw [valuation_prod_pow_eq_boundaryMonomialAt V hN hj' hd' hc', hE]))
    (by rw [← hE]; exact untiltNorm_definingEquation_le_of_corresponds V hN hc' hd' hj (by rw [valuation_prod_pow_eq_boundaryMonomialAt V hN hj hd hc, hE]))
  have a1 : untiltNorm V (j' (C.definingEquation p)) (j' (C.coord i) - WittVector.teichmuller p (τ' (C.coord i))) ≤
      V.v (boundaryMonomialAt C τ) * V.v (τ (C.logFactor i)) := by
    have := untiltNorm_coord_sub_teichmuller_le V hN hc' hd' i; rwa [hE, hν] at this
  have a3 := untiltNorm_coord_sub_le_of_span_eq V hN hj hc hd hd' hS i
  have hpos : 0 < V.v (τ (C.logFactor i)) := by
    rw [← coordinateNormAtCenter_eq_of_corresponds V hN hj hd hc i]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceUltrametric.coordinateNormAtCenter_pos V hj i
  have hbc : V.v (τ (C.coord i)) ≤ V.v (τ (C.logFactor i)) := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor; split_ifs
    · exact le_rfl
    · rw [map_one, Valuation.map_one]; exact V.le_one _
  have a2 := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.max_untiltNorm_teichmuller_sub_div_eq V hN hd' (τ' (C.coord i)) (τ (C.coord i)) (τ (C.logFactor i)) hpos hbc
  have hP : untiltNorm V (j' (C.definingEquation p)) (p : WittVector p O) ≤ V.v (boundaryMonomialAt C τ) := by
    rw [← hE]; exact untiltNorm_le_of_mem_span V hN hd' (natCast_mem_span_of_corresponds V hc')
  rw [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.max_untiltNorm_eq_of_untiltNorm_sub_le V hN hd' _
    (WittVector.teichmuller p (τ' (C.coord i)) - WittVector.teichmuller p (τ (C.coord i))) _ ?_]
  · exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SameCenterUnderTilt.max_eq_max_mul_of_max_div_eq _ _ _ _ _ hpos hP a2
  · have e : j' (C.coord i) - j (C.coord i) -
        (WittVector.teichmuller p (τ' (C.coord i)) - WittVector.teichmuller p (τ (C.coord i))) =
        (j' (C.coord i) - WittVector.teichmuller p (τ' (C.coord i))) -
          (j (C.coord i) - WittVector.teichmuller p (τ (C.coord i))) := by ring
    rw [e]; exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceUltrametric.untiltNorm_sub_le_max V hN hd' _ _).trans (max_le a1 a3)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PolynomialCorrespondence

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PolynomialCorrespondence

universe u

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem correspondencePreservesPolydiscs_of_untiltNormIsValuation (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type u) [CommRing S] (hU : UntiltNormIsValuation V) :
    CorrespondencePreservesPolydiscs V n S := by
  intro _ C j j' τ₀ τ₀' τ τ' ρ hj hj' hd hd' hc hc' hρ hρ1
  have hnu : ∀ i, untiltNorm V (j' (C.definingEquation p)) (j (C.logFactor i)) = V.v (τ (C.logFactor i)) := fun i =>
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceUltrametric.untiltNorm_logFactor_eq_coordinateNormAtCenter V hU hd' hj i).trans (coordinateNormAtCenter_eq_of_corresponds V hU hj hd hc i)
  have hcpos : ∀ i, 0 < V.v (τ (C.logFactor i)) := fun i => by
    rw [← coordinateNormAtCenter_eq_of_corresponds V hU hj hd hc i]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceUltrametric.coordinateNormAtCenter_pos V hj i
  have hfin : (∀ i ∈ C.xs, V.v (τ' (C.coord i)) = V.v (τ (C.coord i))) → ∀ i,
      ((untiltNorm V (j' (C.definingEquation p)) (j' (C.coord i) - j (C.coord i)) : ℝ) < ρ i * (V.v (τ (C.logFactor i)) : ℝ) ↔
        (V.v (τ' (C.coord i) - τ (C.coord i)) : ℝ) < ρ i * (V.v (τ (C.logFactor i)) : ℝ)) := by
    intro H i
    have hk := congrArg (fun x : ℝ≥0 => (x : ℝ)) (max_untiltNorm_coord_sub_eq_max_valuation_coord_sub V hU hj hj' hd hd' hc hc' H i)
    simp only [NNReal.coe_max, NNReal.coe_mul] at hk
    refine Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SameCenterUnderTilt.lt_iff_lt_of_max_eq hk ?_
    exact mul_lt_mul_of_pos_right (hρ i) (by exact_mod_cast hcpos i)
  constructor
  · rintro ⟨hs, hlt⟩
    have H : ∀ i ∈ C.xs, V.v (τ' (C.coord i)) = V.v (τ (C.coord i)) := by
      intro i hi
      have h1 := hlt i
      rw [hnu] at h1
      have h2 : untiltNorm V (j' (C.definingEquation p)) (j' (C.coord i) - j (C.coord i)) <
          untiltNorm V (j' (C.definingEquation p)) (j (C.coord i)) := by
        rw [untiltNorm_coord_eq_of_isLift V hU hd' hj hi, valuation_liftCoord_eq_of_corresponds V hU hj hd hc hi]
        have h3 : ρ i * (V.v (τ (C.logFactor i)) : ℝ) ≤ V.v (τ (C.logFactor i)) :=
          mul_le_of_le_one_left (by positivity) (hρ1 i)
        rw [show C.logFactor i = C.coord i from if_pos hi] at h3 h1
        exact_mod_cast h1.trans_le h3
      have h4 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceUltrametric.untiltNorm_eq_of_untiltNorm_sub_lt V hU hd' _ _ h2
      rw [untiltNorm_coord_eq_of_isLift V hU hd' hj' hi, untiltNorm_coord_eq_of_isLift V hU hd' hj hi] at h4
      rw [← valuation_liftCoord_eq_of_corresponds V hU hj' hd' hc' hi, ← valuation_liftCoord_eq_of_corresponds V hU hj hd hc hi, h4]
    refine ⟨(isNear_iff_tiltUniformlyNear V hc hc' hd hd').1 hs, fun i => (hfin H i).1 ?_⟩
    have := hlt i; rwa [hnu] at this
  · rintro ⟨hs, hlt⟩
    have H : ∀ i ∈ C.xs, V.v (τ' (C.coord i)) = V.v (τ (C.coord i)) := by
      intro i hi
      have h1 := hlt i
      rw [show C.logFactor i = C.coord i from if_pos hi] at h1
      have h3 : ρ i * (V.v (τ (C.coord i)) : ℝ) ≤ V.v (τ (C.coord i)) :=
        mul_le_of_le_one_left (by positivity) (hρ1 i)
      exact Valuation.map_eq_of_sub_lt _ (by exact_mod_cast h1.trans_le h3)
    refine ⟨(isNear_iff_tiltUniformlyNear V hc hc' hd hd').2 hs, fun i => ?_⟩
    rw [hnu]; exact (hfin H i).2 (hlt i)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
