import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedUnitBallRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallRadiusBound
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

universe u

namespace ClosedUnitBall

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ}

theorem untiltNorm_lt_one_iff_constantCoeff {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) (x : WittVector p O) :
    untiltNorm Vp ξ x < 1 ↔ Vp.v (WittVector.constantCoeff x) < 1 := by
  constructor
  · intro h
    by_contra hc
    have h1 : Vp.v (WittVector.constantCoeff x) = 1 := le_antisymm (Vp.le_one _) (not_lt.1 hc)
    have hu : IsUnit x := by
      rw [UntiltLocalRing.isUnit_iff_isUnit_coeff_zero, ← WittVector.constantCoeff_apply]
      exact (UntiltLocalRing.isUnit_iff_v_eq_one Vp _).2 h1
    rw [(ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ).2.2.2.2.2.2.2.2.2.1 x hu] at h
    exact lt_irrefl _ h
  · exact UnitBallSurjectivity.untiltNorm_lt_one_of_v_constantCoeff_lt_one (ChartDistanceProperties.untiltNormIsValuation Vp) hξ x

theorem isDist_of_isLiftOf {π : IdealSheaf Λ K} {U : PointSpace Λ K} {c : ZariskiChart p π U} {P : UntiltPoint Vp Λ K t}
    {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (hL : IsChartLift c (AlgHom.id Λ K) P j τ) :
    IsDistinguished Vp (j (c.C.definingEquation p)) :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.liftEquationIsDistinguished_of_isDistinguishedSubTeichmuller (n := c.n) (S := c.S) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller Vp) c.C j τ hL.2.1

theorem seminorm_eq_untiltNorm_of_isChartLift {π : IdealSheaf Λ K} {U : PointSpace Λ K} {c : ZariskiChart p π U} {P : UntiltPoint Vp Λ K t}
    {j : c.S →+* WittVector p O} {τ : Fin c.n → O}
    (hL : IsChartLift c (AlgHom.id Λ K) P j τ) (a : c.A) (s : c.S) (hs : Ideal.Quotient.mk _ s = c.fch.ι a) :
    P.seminorm ((a : c.A) : K) = untiltNorm Vp (j (c.C.definingEquation p)) (j s) := by
  have h := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.seminorm_algebraMap_eq_untiltNorm_of_isChartLift (K' := K) (c := c) (P := P) (j := j) (τ := τ) hL a s hs
  simpa using h

theorem seminorm_coordinate_eq_v_of_isChartLift {π : IdealSheaf Λ K} {U : PointSpace Λ K} {c : ZariskiChart p π U} {P : UntiltPoint Vp Λ K t}
    {j : c.S →+* WittVector p O} {τ : Fin c.n → O}
    (hL : IsChartLift c (AlgHom.id Λ K) P j τ) {i : Fin c.n} (hi : i ∈ c.C.xs) :
    P.seminorm ((c.xA i : c.A) : K) = Vp.v (τ i) := by
  rw [seminorm_eq_untiltNorm_of_isChartLift hL (c.xA i) (c.C.coord i) (c.hx i).symm]
  obtain ⟨w, hw, he⟩ := hL.2.1.1 i hi
  rw [he, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_teichmuller_mul_unit Vp (isDist_of_isLiftOf hL) _ hw]

theorem constantCoeff_sub_lt_one_of_near {n : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S} {j j' : S →+* WittVector p O}
    (hd' : IsDistinguished Vp (j' (C.definingEquation p))) (hsc : IsNear Vp C j j') (s : S) :
    Vp.v (WittVector.constantCoeff (j' s) - WittVector.constantCoeff (j s)) < 1 := by
  obtain ⟨ϖ, hϖ, hn⟩ := hsc
  have h := hn s
  change Ideal.Quotient.mk _ (j' s) - Ideal.Quotient.mk _ (j s) ∈ _ at h
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 h
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, ← map_sub, Ideal.Quotient.eq] at hb
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hb
  obtain ⟨a, w, ha, -, hξ⟩ := hd'
  have hc := congrArg WittVector.constantCoeff hy
  rw [hξ] at hc
  simp only [map_mul, map_sub, map_add, map_natCast, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero] at hc
  have e : WittVector.constantCoeff (j' s) - WittVector.constantCoeff (j s) =
      (j' s).coeff 0 - (j s).coeff 0 := by simp [WittVector.constantCoeff_apply]
  rw [e]
  have e2 : (j' s).coeff 0 - (j s).coeff 0 = z.coeff 0 * ϖ - y.coeff 0 * (a + (p : O) * w.coeff 0) := by
    rw [hc]; ring
  rw [e2, CharP.cast_eq_zero, zero_mul, add_zero, sub_eq_add_neg]
  refine Valuation.map_add_lt _ ?_ ?_
  · rw [Valuation.map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (Vp.le_one _)) hϖ
  · rw [Valuation.map_neg, Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (Vp.le_one _)) ha

theorem seminorm_lt_one_iff_of_near {π : IdealSheaf Λ K} {U : PointSpace Λ K} {c : ZariskiChart p π U} {P Q : UntiltPoint Vp Λ K t}
    {j j' : c.S →+* WittVector p O} {τ τ' : Fin c.n → O}
    (hChartLiftP : IsChartLift c (AlgHom.id Λ K) P j τ) (hLQ : IsChartLift c (AlgHom.id Λ K) Q j' τ')
    (hsc : IsNear Vp c.C j j') (a : c.A) :
    P.seminorm ((a : c.A) : K) < 1 ↔ Q.seminorm ((a : c.A) : K) < 1 := by
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (c.fch.ι a)
  have hdP := isDist_of_isLiftOf hChartLiftP
  have hdQ := isDist_of_isLiftOf hLQ
  rw [seminorm_eq_untiltNorm_of_isChartLift hChartLiftP a s hs, seminorm_eq_untiltNorm_of_isChartLift hLQ a s hs, NNReal.coe_lt_one, NNReal.coe_lt_one, untiltNorm_lt_one_iff_constantCoeff hdP,
    untiltNorm_lt_one_iff_constantCoeff hdQ]
  have hd := constantCoeff_sub_lt_one_of_near hdQ hsc s
  constructor
  · intro h
    have e : WittVector.constantCoeff (j' s) =
        (WittVector.constantCoeff (j' s) - WittVector.constantCoeff (j s)) + WittVector.constantCoeff (j s) := by ring
    rw [e]; exact Valuation.map_add_lt _ hd h
  · intro h
    have e : WittVector.constantCoeff (j s) =
        -(WittVector.constantCoeff (j' s) - WittVector.constantCoeff (j s)) + WittVector.constantCoeff (j' s) := by ring
    rw [e]; refine Valuation.map_add_lt _ ?_ h
    rw [Valuation.map_neg]; exact hd

end

end ClosedUnitBall

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
