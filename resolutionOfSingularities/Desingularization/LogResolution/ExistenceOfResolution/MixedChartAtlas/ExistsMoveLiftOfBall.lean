import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftExistenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductionsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrinciple
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLiftOfBall
section

open NNReal

universe u w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {nB : ℕ} {SB : Type w'} [CommRing SB]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLiftOfBall.untiltNorm_unit_ne_zero (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB) (j : SB →+* WittVector p O) (τ : Fin nB → O)
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V CB j τ)
    (ξ : WittVector p O) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (i : Fin nB) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j (CB.logCoordOrOne i)) ≠ 0 := by
  obtain ⟨hTm, hmul, -, -, -, -, -, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hD
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne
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

end

section

open NNReal

universe u w'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.exists_moveLift_of_ball {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (nB : ℕ) (SB : Type w') [CommRing SB] : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLiftOfBall V nB SB := by
  intro hAC CB N j jQ τ τQ hN hj hjQ hsc hd
  have hD := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V nB SB CB jQ τQ hjQ
  obtain ⟨hTm, hmul, -, -, -, -, hcong, hdiv, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hD
  obtain ⟨W, hW⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.exists_units_map_prod_coord_pow_eq V CB N j τ hj
  have hr0 : (0 : ℝ≥0) < V.v (∏ i, τ i ^ CB.α i) ^ N := by
    rw [← map_pow]; exact pos_iff_ne_zero.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.v_prod_pow_exponent_pow_ne_zero V CB j τ hj N)
  have hdi : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jQ (CB.equation p)) (jQ (CB.coord i) - j (CB.coord i)) <
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jQ (CB.equation p)) (j (CB.logCoordOrOne i) * j (∏ l, CB.coord l ^ (N * CB.α l))) := by
    intro i
    have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jQ (CB.equation p)) (jQ (CB.coord i) - j (CB.coord i)) / _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jQ (CB.equation p)) (j (CB.logCoordOrOne i)) <
        V.v (∏ i, τ i ^ CB.α i) ^ N :=
      lt_of_le_of_lt (Finset.le_sup (f := fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jQ (CB.equation p)) (jQ (CB.coord i) - j (CB.coord i)) /
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jQ (CB.equation p)) (j (CB.logCoordOrOne i))) (Finset.mem_univ i)) hd
    rw [div_lt_iff₀ (pos_iff_ne_zero.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLiftOfBall.untiltNorm_unit_ne_zero V CB j τ hj _ hD i))] at h1
    rw [hW, hmul, hmul, hTm, hunit _ W.isUnit, mul_one, map_pow, mul_comm]
    exact h1
  have hz : ∀ i, ∃ z : WittVector p O, (jQ (CB.coord i) - j (CB.coord i)) -
      (j (CB.logCoordOrOne i) * j (∏ l, CB.coord l ^ (N * CB.α l))) * z ∈ Ideal.span {jQ (CB.equation p)} ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jQ (CB.equation p)) z < 1 := by
    intro i
    obtain ⟨z, hz⟩ := hdiv _ _ (hdi i).le
    refine ⟨z, hz, ?_⟩
    have e := hcong _ _ hz
    have h2 := hdi i
    rw [e, hmul] at h2
    by_contra hc
    exact absurd h2 (not_lt.2 (le_mul_of_one_le_right zero_le (not_lt.1 hc)))
  choose z hz1 hz2 using hz
  have hb : ∀ i, ∃ c : O, z i - WittVector.teichmuller p c ∈ Ideal.span {jQ (CB.equation p)} :=
    fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.sharpSurjectiveOfAlgClosed V hAC _ hD (z i)
  choose β hβ using hb
  have hβ1 : ∀ i, V.v (β i) < 1 := by
    intro i
    rw [← hTm, ← hcong _ _ (hβ i)]
    exact hz2 i
  obtain ⟨j', hmv, -, -, -, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.existsMoveLift V nB SB hAC CB N j τ β hN hj (fun i => (hβ1 i).le)
  refine ⟨β, hβ1, j', hmv, ?_⟩
  let I : Ideal (WittVector p O) := Ideal.span {jQ (CB.equation p)}
  have hEU := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartMapEqOfCoordsEq V nB SB CB (jQ (CB.equation p)) ((Ideal.Quotient.mk I).comp j')
    ((Ideal.Quotient.mk I).comp jQ) hD ?_ ?_
  · intro s
    rw [← Ideal.Quotient.eq]
    exact RingHom.congr_fun hEU s
  · intro i
    simp only [RingHom.comp_apply]
    rw [Ideal.Quotient.eq]
    have e : j' (CB.coord i) - jQ (CB.coord i) =
        -((j (CB.logCoordOrOne i) * j (∏ l, CB.coord l ^ (N * CB.α l))) * (z i - WittVector.teichmuller p (β i))) -
        ((jQ (CB.coord i) - j (CB.coord i)) - (j (CB.logCoordOrOne i) * j (∏ l, CB.coord l ^ (N * CB.α l))) * z i) := by
      rw [hmv.2 i]; ring
    rw [e]
    exact I.sub_mem (I.neg_mem (I.mul_mem_left _ (hβ i))) (hz1 i)
  · intro s
    simp only [RingHom.comp_apply]
    rw [← map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormKernel.untiltRingNorm_mk V (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hD]
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormKernel.untiltNorm_lt_one_of_v_coeff_zero_lt_one V (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hD _ ?_
    have e : j' s - jQ s = (j' s - j s) - (jQ s - j s) := by ring
    have e2 : (j' s - jQ s).coeff 0 = WittVector.constantCoeff (j' s - jQ s) := rfl
    rw [e2, e, map_sub]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hmv.1 s) (hsc s))

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLiftOfBall
