import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MoveLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.WittChartLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MoveLiftAdditivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NearPointIsMove

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal

universe u w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {nB : ℕ} {SB : Type w'} [CommRing SB]

theorem untiltNorm_logFactor_ne_zero (V : PerfectCompleteValuation p O) (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (j : SB →+* WittVector p O) (τ : Fin nB → O)
    (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB j τ)
    (ξ : WittVector p O) (hD : IsDistinguished V ξ) (i : Fin nB) : untiltNorm V ξ (j (CB.logFactor i)) ≠ 0 := by
  obtain ⟨hTm, hmul, -, -, -, -, -, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hD
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor
  split_ifs with hi
  · obtain ⟨w, hw, he⟩ := hj.1 i hi
    rw [he, hmul, hTm, hunit w hw, mul_one]
    intro h0
    apply hj.2.1
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [V.eq_zero _ h0]
    exact zero_pow (by have := CB.α_pos i hi; omega)
  · rw [map_one, hunit 1 isUnit_one]
    exact one_ne_zero

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NearPointIsMove

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal

universe u w'

theorem nearPointIsMove {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : PerfectCompleteValuation p O) (nB : ℕ) (SB : Type w') [CommRing SB] : NearPointIsMove V nB SB := by
  intro hAC CB N j jQ τ τQ hN hj hjQ hsc hd
  have hD := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V nB SB CB jQ τQ hjQ
  obtain ⟨hTm, hmul, -, -, -, -, hcong, hdiv, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hD
  obtain ⟨W, hW⟩ := MoveLiftExists.exists_unit_map_monomial_pow_eq_teichmuller_mul V CB N j τ hj
  have hdi : ∀ i, untiltNorm V (jQ (CB.definingEquation p)) (jQ (CB.coord i) - j (CB.coord i)) <
      untiltNorm V (jQ (CB.definingEquation p)) (j (CB.logFactor i) * j (∏ l, CB.coord l ^ (N * CB.α l))) := by
    intro i
    have h1 : untiltNorm V (jQ (CB.definingEquation p)) (jQ (CB.coord i) - j (CB.coord i)) / untiltNorm V (jQ (CB.definingEquation p)) (j (CB.logFactor i)) <
        V.v (∏ i, τ i ^ CB.α i) ^ N :=
      lt_of_le_of_lt (Finset.le_sup (f := fun i => untiltNorm V (jQ (CB.definingEquation p)) (jQ (CB.coord i) - j (CB.coord i)) /
        untiltNorm V (jQ (CB.definingEquation p)) (j (CB.logFactor i))) (Finset.mem_univ i)) hd
    rw [div_lt_iff₀ (pos_iff_ne_zero.2 (NearPointIsMove.untiltNorm_logFactor_ne_zero V CB j τ hj _ hD i))] at h1
    rw [hW, hmul, hmul, hTm, hunit _ W.isUnit, mul_one, map_pow, mul_comm]
    exact h1
  have hz : ∀ i, ∃ z : WittVector p O, (jQ (CB.coord i) - j (CB.coord i)) -
      (j (CB.logFactor i) * j (∏ l, CB.coord l ^ (N * CB.α l))) * z ∈ Ideal.span {jQ (CB.definingEquation p)} ∧
      untiltNorm V (jQ (CB.definingEquation p)) z < 1 := by
    intro i
    obtain ⟨z, hz⟩ := hdiv _ _ (hdi i).le
    refine ⟨z, hz, ?_⟩
    have e := hcong _ _ hz
    have h2 := hdi i
    rw [e, hmul] at h2
    by_contra hc
    exact absurd h2 (not_lt.2 (le_mul_of_one_le_right zero_le (not_lt.1 hc)))
  choose z hz1 hz2 using hz
  have hb : ∀ i, ∃ c : O, z i - WittVector.teichmuller p c ∈ Ideal.span {jQ (CB.definingEquation p)} :=
    fun i => Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.sharpSurjectiveOfAlgClosed V hAC _ hD (z i)
  choose β hβ using hb
  have hβ1 : ∀ i, V.v (β i) < 1 := by
    intro i
    rw [← hTm, ← hcong _ _ (hβ i)]
    exact hz2 i
  obtain ⟨j', hmv, -, hdist, -⟩ := moveLiftExists V nB SB hAC CB N j τ β hN hj (fun i => (hβ1 i).le)
  refine ⟨β, hβ1, j', hmv, ?_⟩
  let I : Ideal (WittVector p O) := Ideal.span {jQ (CB.definingEquation p)}
  have hEU := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartMapEqOfCongrTeichmuller V nB SB CB (jQ (CB.definingEquation p)) ((Ideal.Quotient.mk I).comp j')
    ((Ideal.Quotient.mk I).comp jQ) hD ?_ ?_
  · intro s
    rw [← Ideal.Quotient.eq]
    exact RingHom.congr_fun hEU s
  · intro i
    simp only [RingHom.comp_apply]
    rw [Ideal.Quotient.eq]
    have e : j' (CB.coord i) - jQ (CB.coord i) =
        -((j (CB.logFactor i) * j (∏ l, CB.coord l ^ (N * CB.α l))) * (z i - WittVector.teichmuller p (β i))) -
        ((jQ (CB.coord i) - j (CB.coord i)) - (j (CB.logFactor i) * j (∏ l, CB.coord l ^ (N * CB.α l))) * z i) := by
      rw [hmv.2 i]; ring
    rw [e]
    exact I.sub_mem (I.neg_mem (I.mul_mem_left _ (hβ i))) (hz1 i)
  · obtain ⟨ϖ, hϖ, hm⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.exists_sub_mem_span_of_isNear (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftAdditive.isNear_trans
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_symm (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V nB SB CB j τ hj) hdist hmv.1) hsc)
    refine ⟨ϖ, hϖ, fun s => ?_⟩
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 (hm s)
    simp only [RingHom.comp_apply]
    rw [← map_sub, ← neg_sub, ← hab, map_neg, map_add, map_mul, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self (jQ (CB.definingEquation p))), mul_zero, add_zero]
    exact neg_mem (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
