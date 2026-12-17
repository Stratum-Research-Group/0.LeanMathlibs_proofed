import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltNormTeichmullerDifference
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ConstantCoeffTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ChartDistanceUltrametric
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

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PolynomialCorrespondence.untiltNormMonoidHom (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) :
    WittVector p O →* ℝ≥0 where
  toFun := untiltNorm V ξ
  map_one' := (hN ξ hξ).2.2.2.2.2.2.2.2.2.1 1 isUnit_one
  map_mul' := (hN ξ hξ).2.1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PolynomialCorrespondence.untiltNorm_le_of_mem_span (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {x : WittVector p O}
    {c : O} (h : x ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O))) :
    untiltNorm V ξ x ≤ V.v c := ((hN ξ hξ).2.2.2.1 x c).2 h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PolynomialCorrespondence.mem_span_of_untiltNorm_le (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {x : WittVector p O}
    {c : O} (h : untiltNorm V ξ x ≤ V.v c) :
    x ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) :=
  ((hN ξ hξ).2.2.2.1 x c).1 h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PolynomialCorrespondence.monomial_mem_span_of_corresponds {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j : S →+* WittVector p O} {τ : S →+* O}
    (hc : Corresponds V C j τ) :
    j (∏ i, C.coord i ^ C.α i) ∈
      Ideal.span ({WittVector.teichmuller p (boundaryMonomialAt C τ), j (C.definingEquation p)} : Set (WittVector p O)) := by
  have h := hc.2.2 (∏ i, C.coord i ^ C.α i)
  have e : τ (∏ i, C.coord i ^ C.α i) = boundaryMonomialAt C τ := by simp [boundaryMonomialAt, map_prod, map_pow]
  rw [e] at h
  have := Ideal.add_mem _ h (Ideal.subset_span (Set.mem_insert _ _))
  rwa [sub_add_cancel] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PolynomialCorrespondence.natCast_mem_span_of_corresponds {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j : S →+* WittVector p O} {τ : S →+* O}
    (hc : Corresponds V C j τ) :
    (p : WittVector p O) ∈
      Ideal.span ({WittVector.teichmuller p (boundaryMonomialAt C τ), j (C.definingEquation p)} : Set (WittVector p O)) := by
  have e : (p : WittVector p O) = j (C.definingEquation p) + j (∏ i, C.coord i ^ C.α i) * j C.g := by
    simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.definingEquation, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, map_sub, map_mul, map_natCast]; ring
  rw [e]
  exact Ideal.add_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    (Ideal.mul_mem_right _ _ (monomial_mem_span_of_corresponds V hc))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PolynomialCorrespondence.coord_ne_zero_of_boundaryMonomialAt_ne_zero {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {τ : S →+* O} (h : boundaryMonomialAt C τ ≠ 0) {i : Fin n}
    (hi : i ∈ C.xs) : τ (C.coord i) ≠ 0 := fun h0 => h (by
  unfold boundaryMonomialAt
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (by rw [h0]; exact zero_pow (by have := C.α_pos i hi; omega)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PolynomialCorrespondence.untiltNorm_coord_eq_of_isLift (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j : S →+* WittVector p O}
    {τ₀ : Fin n → O} (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀) {i : Fin n} (hi : i ∈ C.xs) :
    untiltNorm V ξ (j (C.coord i)) = V.v (τ₀ i) := by
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceUltrametric.untiltNorm_logFactor_eq_coordinateNormAtCenter V hN hξ hj i
  rwa [show C.logFactor i = C.coord i from if_pos hi, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceUltrametric.coordinateNormAtCenter, if_pos hi] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PolynomialCorrespondence.valuation_liftCoord_eq_of_corresponds (hN : UntiltNormIsValuation V) {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j : S →+* WittVector p O}
    {τ₀ : Fin n → O}
    {τ : S →+* O} (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀) (hd : IsDistinguished V (j (C.definingEquation p)))
    (hc : Corresponds V C j τ)
    {i : Fin n} (hi : i ∈ C.xs) : V.v (τ₀ i) = V.v (τ (C.coord i)) := by
  have hpos : 0 < V.v (τ (C.coord i)) :=
    pos_iff_ne_zero.2 fun h => coord_ne_zero_of_boundaryMonomialAt_ne_zero hc.1.1 hi (V.eq_zero _ h)
  have h1 := hc.2.1 i hi
  have hlt : untiltNorm V (j (C.definingEquation p)) (j (C.coord i) - WittVector.teichmuller p (τ (C.coord i))) <
      untiltNorm V (j (C.definingEquation p)) (WittVector.teichmuller p (τ (C.coord i))) := by
    rw [(hN _ hd).1]
    calc _ ≤ _ := h1
      _ < 1 * V.v (τ (C.coord i)) := mul_lt_mul_of_pos_right hc.1.2 hpos
      _ = _ := one_mul _
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceUltrametric.untiltNorm_eq_of_untiltNorm_sub_lt V hN hd _ _ hlt
  rwa [untiltNorm_coord_eq_of_isLift V hN hd hj hi, (hN _ hd).1] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PolynomialCorrespondence.coordinateNormAtCenter_eq_of_corresponds (hN : UntiltNormIsValuation V) {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j : S →+* WittVector p O}
    {τ₀ : Fin n → O}
    {τ : S →+* O} (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀) (hd : IsDistinguished V (j (C.definingEquation p)))
    (hc : Corresponds V C j τ)
    (i : Fin n) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceUltrametric.coordinateNormAtCenter V C τ₀ i = V.v (τ (C.logFactor i)) := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceUltrametric.coordinateNormAtCenter Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor
  split_ifs with hi
  · exact valuation_liftCoord_eq_of_corresponds V hN hj hd hc hi
  · simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PolynomialCorrespondence.valuation_prod_pow_eq_boundaryMonomialAt (hN : UntiltNormIsValuation V) {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j : S →+* WittVector p O}
    {τ₀ : Fin n → O}
    {τ : S →+* O} (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀) (hd : IsDistinguished V (j (C.definingEquation p)))
    (hc : Corresponds V C j τ) :
    V.v (∏ i, τ₀ i ^ C.α i) = V.v (boundaryMonomialAt C τ) := by
  unfold boundaryMonomialAt
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow]
  by_cases hi : i ∈ C.xs
  · rw [valuation_liftCoord_eq_of_corresponds V hN hj hd hc hi]
  · rw [C.α_zero i hi, pow_zero, pow_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PolynomialCorrespondence.span_pair_eq_of_untiltNorm_le (hN : UntiltNormIsValuation V) {ξ ξ' : WittVector p O} (hξ : IsDistinguished V ξ) (hξ' : IsDistinguished V ξ')
    (d : O)
    (h1 : untiltNorm V ξ ξ' ≤ V.v d) (h2 : untiltNorm V ξ' ξ ≤ V.v d) :
    Ideal.span ({WittVector.teichmuller p d, ξ} : Set (WittVector p O)) =
      Ideal.span ({WittVector.teichmuller p d, ξ'} : Set (WittVector p O)) := by
  have k1 := mem_span_of_untiltNorm_le V hN hξ h1
  have k2 := mem_span_of_untiltNorm_le V hN hξ' h2
  apply le_antisymm
  · rw [Ideal.span_le]; intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · exact k2
  · rw [Ideal.span_le]; intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · exact k1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PolynomialCorrespondence
