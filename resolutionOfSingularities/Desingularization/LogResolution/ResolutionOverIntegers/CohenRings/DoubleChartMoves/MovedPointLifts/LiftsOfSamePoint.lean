import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.LiftsAndMonomialNorms
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.OpenBallConstantCoeff
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LiftMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SchwarzUntiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.NearnessViaTeichmullerSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal

universe u

namespace LiftDifference

variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.LiftDifference.add_add_sub_add_add_sub_sub_eq {R : Type*} [CommRing R] (a b c a' b' c' : R) :
    a + b + c - (a' + b' + c') - (b + -b') = (a - a') + (c - c') := by ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.LiftDifference.sub_mem_span_untiltGenerator {π : IdealSheaf k K} {U : PointSpace k K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (ι : K →ₐ[k] K') (Q : UntiltPoint Vp k K' t)
    (j j' : c.S →+* WittVector p O) (τ τ' : Fin c.n → O)
    (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c ι Q j τ) (hj' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c ι Q j' τ') (s : c.S) :
    j s - j' s ∈ Ideal.span {Q.ξ} := by
  have hCy := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  have := (hCy Q.ξ Q.dist).2.1
  have hinj := IsFractionRing.injective (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ)
  obtain ⟨-, hmul, hadd, -, h0, hle, hcong, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp Q.ξ Q.dist
  have hF := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.span_lift_definingEquation_eq_span_untiltGenerator hCy hj
  have hF' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.span_lift_definingEquation_eq_span_untiltGenerator hCy hj'
  have hx : untiltNorm Vp Q.ξ (j c.C.monomial) < 1 := by
    rw [StrictLogChart.monomial, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_boundaryMonomial_eq_valuation Vp c.C hj.2.1 Q.dist]; exact hj.2.1.2.2
  have hx' : untiltNorm Vp Q.ξ (j' c.C.monomial) < 1 := by
    rw [StrictLogChart.monomial, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_boundaryMonomial_eq_valuation Vp c.C hj'.2.1 Q.dist]; exact hj'.2.1.2.2
  set ρ := max (untiltNorm Vp Q.ξ (j c.C.monomial)) (untiltNorm Vp Q.ξ (j' c.C.monomial)) with hρ
  have hρ1 : ρ < 1 := max_lt hx hx'
  have key : ∀ m : ℕ, untiltNorm Vp Q.ξ (j s - j' s) ≤ ρ ^ m := by
    intro m
    obtain ⟨r, y, hy⟩ := (c.fch.modπ m).1 s
    obtain ⟨sr, hsr⟩ := Ideal.Quotient.mk_surjective (c.fch.ι r)
    rw [← hsr, ← map_sub, Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hy
    obtain ⟨z, hz⟩ := hy
    obtain ⟨h₁, e₁⟩ := hj.2.2 r sr hsr
    obtain ⟨h₂, e₂⟩ := hj'.2.2 r sr hsr
    have h1 : j sr - j' sr ∈ Ideal.span {Q.ξ} := Ideal.Quotient.eq.mp (hinj (e₁.trans e₂.symm))
    have hs : s = sr + c.C.monomial ^ m * y + z * c.C.definingEquation p := by rw [hz]; ring
    have h2 : j (c.C.definingEquation p) ∈ Ideal.span {Q.ξ} := hF ▸ Ideal.subset_span rfl
    have h3 : j' (c.C.definingEquation p) ∈ Ideal.span {Q.ξ} := hF' ▸ Ideal.subset_span rfl
    have ej : j s = j sr + j c.C.monomial ^ m * j y + j z * j (c.C.definingEquation p) := by
      rw [← map_pow, ← map_mul, ← map_mul, ← map_add, ← map_add, ← hs]
    have ej' : j' s = j' sr + j' c.C.monomial ^ m * j' y + j' z * j' (c.C.definingEquation p) := by
      rw [← map_pow, ← map_mul, ← map_mul, ← map_add, ← map_add, ← hs]
    have e : j s - j' s - (j c.C.monomial ^ m * j y + -(j' c.C.monomial ^ m * j' y)) ∈ Ideal.span {Q.ξ} := by
      rw [ej, ej', add_add_sub_add_add_sub_sub_eq]
      exact Ideal.add_mem _ h1 (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h2) (Ideal.mul_mem_left _ _ h3))
    rw [hcong _ _ e]
    refine (hadd _ _).trans (max_le ?_ ?_)
    · rw [hmul, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_pow Vp Q.dist]
      exact (mul_le_of_le_one_right' (hle _)).trans (pow_le_pow_left₀ zero_le (le_max_left _ _) m)
    · rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_neg Vp Q.dist, hmul, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_pow Vp Q.dist]
      exact (mul_le_of_le_one_right' (hle _)).trans (pow_le_pow_left₀ zero_le (le_max_right _ _) m)
  rw [← h0]
  by_contra hne
  obtain ⟨m, hm⟩ := NNReal.exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 hne) hρ1
  exact absurd (key m) (not_le.2 hm)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.LiftDifference.sub_mem_span_definingEquation {π : IdealSheaf k K} {U : PointSpace k K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (ι : K →ₐ[k] K') (Q : UntiltPoint Vp k K' t)
    (j j' : c.S →+* WittVector p O) (τ τ' : Fin c.n → O)
    (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c ι Q j τ) (hj' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c ι Q j' τ') (s : c.S) :
    j s - j' s ∈ Ideal.span {j' (c.C.definingEquation p)} := by
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.span_lift_definingEquation_eq_span_untiltGenerator (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) hj']
  exact sub_mem_span_untiltGenerator c ι Q j j' τ τ' hj hj' s

end LiftDifference

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.liftsOfSamePointNear (k : Type u) [CommRing k] : LiftsOfSamePointNear k := by
  intro K K' _ _ _ _ p _ O _ _ _ Vp mt t _ π U c ι Q j j' τ τ' hj hj'
  have hmem := LiftDifference.sub_mem_span_definingEquation c ι Q j j' τ τ' hj hj'
  have hd : IsDistinguished Vp (j' (c.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp c.n c.S c.C j' τ' hj'.2.1
  refine ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_of_sub_mem_span 0 (by rw [map_zero]; exact zero_lt_one) fun s => ?_, ?_⟩
  · have := (Ideal.span {j' (c.C.definingEquation p)}).neg_mem (hmem s)
    rw [neg_sub] at this
    exact Ideal.span_mono (by simp) this
  · refine le_antisymm (Finset.sup_le fun i _ => ?_) bot_le
    have h0 : untiltNorm Vp (j' (c.C.definingEquation p)) (j' (c.C.coord i) - j (c.C.coord i)) = 0 := by
      rw [(Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hd).2.2.2.2.1]
      have := (Ideal.span {j' (c.C.definingEquation p)}).neg_mem (hmem (c.C.coord i))
      rwa [neg_sub] at this
    rw [h0, zero_div]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
