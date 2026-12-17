import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.UntiltNormDefiningEquation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CorrespondencePolydiscs
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CorrespondencePolynomialCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.BallPointSurjectivity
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

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PolynomialCorrespondence.valuation_constantCoeff_le_max_of_mem_span {c a : O} {w ξ x : WittVector p O}
    (he : ξ = WittVector.teichmuller p a + (p : WittVector p O) * w)
    (hx : x ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O))) :
    V.v (WittVector.constantCoeff x) ≤ max (V.v c) (V.v a) := by
  obtain ⟨y, z, hyz⟩ := Ideal.mem_span_pair.1 hx
  have e : WittVector.constantCoeff x =
      WittVector.constantCoeff y * c + WittVector.constantCoeff z * a := by
    rw [← hyz, he, map_add, map_mul, map_mul, map_add, map_mul, CorrespondenceIffNearTeichmullerLift.constantCoeff_teichmuller, CorrespondenceIffNearTeichmullerLift.constantCoeff_teichmuller,
      CorrespondenceIffNearTeichmullerLift.constantCoeff_natCast_prime, zero_mul, add_zero]
  rw [e]
  refine (V.v.map_add _ _).trans (max_le_max ?_ ?_)
  · rw [map_mul]; exact mul_le_of_le_one_left (by positivity) (V.le_one _)
  · rw [map_mul]; exact mul_le_of_le_one_left (by positivity) (V.le_one _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PolynomialCorrespondence.isNear_iff_tiltUniformlyNear {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j j' : S →+* WittVector p O} {τ τ' : S →+* O}
    (hc : Corresponds V C j τ)
    (hc' : Corresponds V C j' τ') (hd : IsDistinguished V (j (C.definingEquation p))) (hd' : IsDistinguished V (j' (C.definingEquation p))) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j' ↔ TiltUniformlyNear V τ τ' := by
  obtain ⟨a, w, ha, hw, he⟩ := hd
  obtain ⟨a', w', ha', hw', he'⟩ := hd'
  have key : ∀ ϖ1 : O, V.v ϖ1 < 1 → ∃ c : O, V.v c < 1 ∧ V.v ϖ1 ≤ V.v c ∧ V.v (boundaryMonomialAt C τ') ≤ V.v c ∧
      V.v a' ≤ V.v c ∧ V.v a ≤ V.v c ∧ V.v (boundaryMonomialAt C τ) ≤ V.v c := by
    intro ϖ1 hϖ1
    obtain ⟨c, hc1, hle⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.exists_lt_one_le_valuation V
      (max (max (V.v ϖ1) (V.v (boundaryMonomialAt C τ'))) (max (max (V.v a') (V.v a)) (V.v (boundaryMonomialAt C τ))))
      (max_lt (max_lt hϖ1 hc'.1.2) (max_lt (max_lt ha' ha) hc.1.2))
    exact ⟨c, hc1, le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hle,
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hle,
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hle,
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hle,
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hle⟩
  constructor
  · intro hs
    obtain ⟨ϖ1, hϖ1, hs1⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.exists_sub_mem_span_of_isNear hs
    obtain ⟨c, hc1, l1, l2, l3, l4, l5⟩ := key ϖ1 hϖ1
    refine ⟨c, hc1, fun s => ?_⟩
    have e : τ' s - τ s = WittVector.constantCoeff (j' s - j s) -
        WittVector.constantCoeff (j' s - WittVector.teichmuller p (τ' s)) +
        WittVector.constantCoeff (j s - WittVector.teichmuller p (τ s)) := by
      rw [map_sub, map_sub, map_sub, CorrespondenceIffNearTeichmullerLift.constantCoeff_teichmuller, CorrespondenceIffNearTeichmullerLift.constantCoeff_teichmuller]; ring
    rw [e]
    have b1 := valuation_constantCoeff_le_max_of_mem_span V he' (hs1 s)
    have b2 := valuation_constantCoeff_le_max_of_mem_span V he' (hc'.2.2 s)
    have b3 := valuation_constantCoeff_le_max_of_mem_span V he (hc.2.2 s)
    refine (V.v.map_add _ _).trans (max_le ((V.v.map_sub _ _).trans (max_le ?_ ?_)) ?_)
    · exact b1.trans (max_le l1 l3)
    · exact b2.trans (max_le l2 l3)
    · exact b3.trans (max_le l5 l4)
  · rintro ⟨ϖ0, hϖ0, hs0⟩
    obtain ⟨c, hc1, l0, l2, l3, l4, l5⟩ := key ϖ0 hϖ0
    refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_of_sub_mem_span c hc1 fun s => ?_
    have hpJ : (p : WittVector p O) ∈
        Ideal.span ({WittVector.teichmuller p c, j' (C.definingEquation p)} : Set (WittVector p O)) :=
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.natCast_mem_span_teichmuller_of_le V a' w' hw' he' c l3
    have m1 : j' s - WittVector.teichmuller p (τ' s) ∈
        Ideal.span ({WittVector.teichmuller p c, j' (C.definingEquation p)} : Set (WittVector p O)) := by
      refine Ideal.span_le.2 ?_ (hc'.2.2 s)
      rw [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.teichmuller_mem_span_of_le V l2 _, Ideal.subset_span (by simp)⟩
    have m2 : j s - WittVector.teichmuller p (τ s) ∈
        Ideal.span ({WittVector.teichmuller p c, j' (C.definingEquation p)} : Set (WittVector p O)) := by
      refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.span_teichmuller_le_span_teichmuller V a' a w' w hw' he' he c l3 l4 (Ideal.span_le.2 ?_ (hc.2.2 s))
      rw [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.teichmuller_mem_span_of_le V l5 _, Ideal.subset_span (by simp)⟩
    have m3 : WittVector.teichmuller p (τ' s) - WittVector.teichmuller p (τ s) ∈
        Ideal.span ({WittVector.teichmuller p c, j' (C.definingEquation p)} : Set (WittVector p O)) := by
      obtain ⟨d, hd⟩ := V.dvd_of_le (τ' s - τ s) c ((hs0 s).trans l0)
      obtain ⟨y, hy⟩ := CorrespondenceIffNearTeichmullerLift.exists_eq_prime_mul_of_constantCoeff_eq_zero
        (WittVector.teichmuller p (τ' s) - WittVector.teichmuller p (τ s) -
          WittVector.teichmuller p c * WittVector.teichmuller p d) (by
        rw [map_sub, map_sub, map_mul, CorrespondenceIffNearTeichmullerLift.constantCoeff_teichmuller, CorrespondenceIffNearTeichmullerLift.constantCoeff_teichmuller, CorrespondenceIffNearTeichmullerLift.constantCoeff_teichmuller,
          CorrespondenceIffNearTeichmullerLift.constantCoeff_teichmuller, ← hd, sub_self])
      have e : WittVector.teichmuller p (τ' s) - WittVector.teichmuller p (τ s) =
          WittVector.teichmuller p c * WittVector.teichmuller p d + (p : WittVector p O) * y := by
        linear_combination hy
      rw [e]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_right _ _ hpJ)
    have e : j' s - j s = (j' s - WittVector.teichmuller p (τ' s)) -
        (j s - WittVector.teichmuller p (τ s)) +
        (WittVector.teichmuller p (τ' s) - WittVector.teichmuller p (τ s)) := by ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.sub_mem _ m1 m2) m3

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PolynomialCorrespondence
