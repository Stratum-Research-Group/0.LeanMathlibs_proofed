import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.ChartLiftTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NearPointMove
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SeparatedBallLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)

universe u w w'

namespace TwistedMoveLift

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)

theorem untiltNorm_congr_of_span_eq {ξ ξ' : WittVector p O} (h : Ideal.span {ξ} = Ideal.span {ξ'}) (x : WittVector p O) :
    untiltNorm Vp ξ x = untiltNorm Vp ξ' x := by
  simp only [untiltNorm, Ideal.span_insert, h]

theorem isNear_of_sub_mem_span_definingEquation {n : ℕ} {S : Type w} [CommRing S] {C : StrictLogChart p n S} {j j' : S →+* WittVector p O}
    (h : ∀ s, j' s - j s ∈ Ideal.span {j' (C.definingEquation p)}) : IsNear Vp C j j' :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_of_sub_mem_span 0 (by rw [map_zero]; exact zero_lt_one) fun s =>
    Ideal.span_mono (Set.subset_insert _ _) (h s)

theorem isLift_of_isMoveLift {nB : ℕ} {SB : Type w'} [CommRing SB] (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) {N : ℕ} (hN : 1 ≤ N)
    {j jβ : SB →+* WittVector p O} {τ β : Fin nB → O} (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp CB j τ)
    (hβ : ∀ i, Vp.v (β i) ≤ 1)
    (hm : IsMoveLift Vp CB N j β jβ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp CB jβ τ := by
  refine ⟨fun i hi => ?_, hj.2⟩
  obtain ⟨w, hw, he⟩ := hj.1 i hi
  obtain ⟨W, hW⟩ := MoveLiftExists.exists_unit_map_monomial_pow_eq_teichmuller_mul Vp CB N j τ hj
  have hlt : Vp.v ((∏ i, τ i ^ CB.α i) ^ N * β i) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hβ i)) (MoveLiftExists.v_prod_pow_exponent_pow_lt_one Vp CB j τ hj N hN)
  refine ⟨w * (1 + WittVector.teichmuller p ((∏ i, τ i ^ CB.α i) ^ N * β i) * (W : WittVector p O)),
    hw.mul (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.isUnit_one_add_teichmuller_mul Vp _ hlt _), ?_⟩
  have hν : CB.logFactor i = CB.coord i := by simp [StrictLogChart.logFactor, hi]
  rw [hm.2 i, hν, he, hW, map_mul]
  ring

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tt : Fin mt → k}

theorem sub_mem_span_untiltGenerator_of_isChartLift (hC : UntiltFieldIsValued Vp) {π : IdealSheaf k K} {U : PointSpace k K} {ι : K →ₐ[k] K'} {c : ZariskiChart p π U}
    {Q : UntiltPoint Vp k K' tt} {j j' : c.S →+* WittVector p O} {τ τ' : Fin c.n → O} (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c ι Q j τ)
    (hL' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c ι Q j' τ') (s : c.S) : j' s - j s ∈ Ideal.span {Q.ξ} := by
  haveI : IsDomain (UntiltRing Vp Q.ξ) := (hC Q.ξ Q.dist).2.1
  obtain ⟨-, hmul, hadd, -, hzero, hle1, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp Q.ξ Q.dist
  have hneg := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.untiltNorm_neg (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) Q.dist
  set ρ : ℝ≥0 := max (Vp.v (∏ i, τ i ^ c.C.α i)) (Vp.v (∏ i, τ' i ^ c.C.α i)) with hρ
  have hρ1 : ρ < 1 := max_lt hL.2.1.2.2 hL'.2.1.2.2
  have hpow : ∀ {g : c.S →+* WittVector p O} {σ : Fin c.n → O}, IsLift Vp c.C g σ →
      Vp.v (∏ i, σ i ^ c.C.α i) ≤ ρ →
      ∀ (m : ℕ) (y : c.S), untiltNorm Vp Q.ξ (g (c.C.monomial ^ m * y)) ≤ ρ ^ m := fun {g σ} hg hle m y => by
    induction m with
    | zero => rw [pow_zero ρ]; exact hle1 _
    | succ m ih =>
      rw [pow_succ', mul_assoc, map_mul, hmul, pow_succ', StrictLogChart.monomial, untiltNorm_map_prod_coord_pow Q.dist c.C hg]
      exact mul_le_mul' hle ih
  have key : ∀ m : ℕ, untiltNorm Vp Q.ξ (j' s - j s) ≤ ρ ^ m := fun m => by
    obtain ⟨a, y, hy⟩ := (c.fch.modπ m).1 s
    have hs : Ideal.Quotient.mk _ (s - c.C.monomial ^ m * y) = c.fch.ι a := by rw [map_sub, ← hy]; ring
    obtain ⟨h, e⟩ := hL.2.2 a _ hs
    obtain ⟨h', e'⟩ := hL'.2.2 a _ hs
    have h0 : j' (s - c.C.monomial ^ m * y) - j (s - c.C.monomial ^ m * y) ∈ Ideal.span {Q.ξ} :=
      Ideal.Quotient.eq.1 (IsFractionRing.injective (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (e'.trans e.symm))
    have ee : j' s - j s = (j' (s - c.C.monomial ^ m * y) - j (s - c.C.monomial ^ m * y)) +
        (j' (c.C.monomial ^ m * y) + -j (c.C.monomial ^ m * y)) := by rw [map_sub, map_sub]; ring
    rw [ee]
    refine (hadd _ _).trans (max_le (by rw [(hzero _).2 h0]; exact zero_le) ((hadd _ _).trans (max_le ?_ ?_)))
    · exact hpow hL'.2.1 (le_max_right _ _) m y
    · rw [hneg]; exact hpow hL.2.1 (le_max_left _ _) m y
  refine (hzero _).1 (le_antisymm ?_ zero_le)
  exact ge_of_tendsto' (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hρ1) key

theorem span_definingEquation_eq_span_untiltGenerator (hC : UntiltFieldIsValued Vp) {π : IdealSheaf k K} {U : PointSpace k K} {ι : K →ₐ[k] K'} {c : ZariskiChart p π U}
    {Q : UntiltPoint Vp k K' tt} {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c ι Q j τ) :
    Ideal.span {j (c.C.definingEquation p)} = Ideal.span {Q.ξ} := by
  have hm := definingEquation_mem_span_untiltGenerator hC hL
  obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton.1 hm
  have hu := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isUnitOfDistinguishedDvd Vp _ _ c' Q.dist
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp c.n c.S c.C j τ hL.2.1) hc'
  rw [hc']
  exact Ideal.span_singleton_mul_right_unit hu _

end

end TwistedMoveLift

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
