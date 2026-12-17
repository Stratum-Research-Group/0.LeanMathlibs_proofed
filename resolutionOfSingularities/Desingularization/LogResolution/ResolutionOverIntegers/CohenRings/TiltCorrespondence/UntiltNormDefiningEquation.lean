import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.UntiltNormSpanCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SameCenterUnderTilt end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SameCenterUnderTilt
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PolynomialCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PolynomialCorrespondence

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal

universe u w

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {n : ℕ} {S : Type w} [CommRing S] (V : PerfectCompleteValuation p O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PolynomialCorrespondence.untiltNorm_monomial_eq_of_isLift (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j : S →+* WittVector p O}
    {τ₀ : Fin n → O} (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀) :
    untiltNorm V ξ (j (∏ i, C.coord i ^ C.α i)) = V.v (∏ i, τ₀ i ^ C.α i) := by
  have hpow : ∀ (x : WittVector p O) (k : ℕ), untiltNorm V ξ (x ^ k) = untiltNorm V ξ x ^ k :=
    fun x k => map_pow (untiltNormMonoidHom V hN hξ) x k
  have hprod : ∀ f : Fin n → WittVector p O, untiltNorm V ξ (∏ i, f i) = ∏ i, untiltNorm V ξ (f i) :=
    fun f => map_prod (untiltNormMonoidHom V hN hξ) f Finset.univ
  rw [map_prod, hprod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, hpow, map_pow]
  by_cases hi : i ∈ C.xs
  · rw [untiltNorm_coord_eq_of_isLift V hN hξ hj hi]
  · rw [C.α_zero i hi, pow_zero, pow_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PolynomialCorrespondence.untiltNorm_definingEquation_le_of_corresponds (hN : UntiltNormIsValuation V) {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j j' : S →+* WittVector p O}
    {τ : S →+* O}
    {τ₀' : Fin n → O} (hc : Corresponds V C j τ) (hd : IsDistinguished V (j (C.definingEquation p)))
    (hj' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j' τ₀')
    (hle : V.v (∏ i, τ₀' i ^ C.α i) ≤ V.v (boundaryMonomialAt C τ)) :
    untiltNorm V (j (C.definingEquation p)) (j' (C.definingEquation p)) ≤ V.v (boundaryMonomialAt C τ) := by
  have e : j' (C.definingEquation p) = (p : WittVector p O) - j' (∏ i, C.coord i ^ C.α i) * j' C.g := by
    simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.definingEquation, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, map_sub, map_mul, map_natCast]
  rw [e]
  refine (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceUltrametric.untiltNorm_sub_le_max V hN hd _ _).trans (max_le ?_ ?_)
  · exact untiltNorm_le_of_mem_span V hN hd (natCast_mem_span_of_corresponds V hc)
  · rw [(hN _ hd).2.1, untiltNorm_monomial_eq_of_isLift V hN hd hj']
    exact (mul_le_of_le_one_right (by positivity) ((hN _ hd).2.2.2.2.2.1 _)).trans hle

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PolynomialCorrespondence.untiltNorm_coord_sub_teichmuller_le (hN : UntiltNormIsValuation V) {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j : S →+* WittVector p O}
    {τ : S →+* O}
    (hc : Corresponds V C j τ) (hd : IsDistinguished V (j (C.definingEquation p))) (i : Fin n) :
    untiltNorm V (j (C.definingEquation p)) (j (C.coord i) - WittVector.teichmuller p (τ (C.coord i))) ≤
      V.v (boundaryMonomialAt C τ) * V.v (τ (C.logFactor i)) := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor
  split_ifs with hi
  · exact hc.2.1 i hi
  · rw [map_one, Valuation.map_one, mul_one]
    exact untiltNorm_le_of_mem_span V hN hd (hc.2.2 (C.coord i))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PolynomialCorrespondence.untiltNorm_coord_sub_le_of_span_eq (hN : UntiltNormIsValuation V) {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j : S →+* WittVector p O}
    {τ₀ : Fin n → O}
    {τ : S →+* O} {ξ' : WittVector p O} (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀) (hc : Corresponds V C j τ)
    (hd : IsDistinguished V (j (C.definingEquation p)))
    (hd' : IsDistinguished V ξ')
    (hS : Ideal.span ({WittVector.teichmuller p (boundaryMonomialAt C τ), j (C.definingEquation p)} : Set (WittVector p O)) =
      Ideal.span ({WittVector.teichmuller p (boundaryMonomialAt C τ), ξ'} : Set (WittVector p O)))
    (i : Fin n) :
    untiltNorm V ξ' (j (C.coord i) - WittVector.teichmuller p (τ (C.coord i))) ≤
      V.v (boundaryMonomialAt C τ) * V.v (τ (C.logFactor i)) := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor
  split_ifs with hi
  · obtain ⟨w, -, hw⟩ := hj.1 i hi
    obtain ⟨e, he⟩ := V.dvd_of_le (τ₀ i) (τ (C.coord i)) (valuation_liftCoord_eq_of_corresponds V hN hj hd hc hi).le
    have hpos : 0 < V.v (τ (C.coord i)) :=
      pos_iff_ne_zero.2 fun h => coord_ne_zero_of_boundaryMonomialAt_ne_zero hc.1.1 hi (V.eq_zero _ h)
    have ef : j (C.coord i) - WittVector.teichmuller p (τ (C.coord i)) =
        WittVector.teichmuller p (τ (C.coord i)) * (WittVector.teichmuller p e * w - 1) := by
      rw [hw, he, map_mul]; ring
    have h1 := hc.2.1 i hi
    rw [ef, (hN _ hd).2.1, (hN _ hd).1, mul_comm (V.v (boundaryMonomialAt C τ))] at h1
    have h2 := le_of_mul_le_mul_left h1 hpos
    have h3 := untiltNorm_le_of_mem_span V hN hd' (hS ▸ mem_span_of_untiltNorm_le V hN hd h2)
    rw [ef, (hN _ hd').2.1, (hN _ hd').1, mul_comm (V.v (boundaryMonomialAt C τ))]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  · rw [map_one, Valuation.map_one, mul_one]
    exact untiltNorm_le_of_mem_span V hN hd' (hS ▸ hc.2.2 (C.coord i))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PolynomialCorrespondence
