import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.SpanInPowExponents
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.SupNormOnBallPower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LiftMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SchwarzUntiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations end Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations


namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.UntiltNormBounds

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
variable {n : ℕ} {S : Type u} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.UntiltNormBounds.untiltNorm_le_supBall (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {j : S →+* WittVector p O} {τ : Fin n → O} (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C j τ)
    (hd : IsDistinguished Vp (j (C.definingEquation p))) (r : ℝ≥0) (h : S) : untiltNorm Vp (j (C.definingEquation p)) (j h) ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall Vp C j r h := by
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp
  refine le_csSup ⟨1, ?_⟩ ⟨j, τ, hL, hd, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall.isNear_refl Vp C j, ?_, rfl⟩
  · rintro x ⟨j', τ', -, hd', -, -, rfl⟩
    exact (hN _ hd').2.2.2.2.2.1 _
  · rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall.chartDistance_self Vp hN hd]
    exact zero_le

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.UntiltNormBounds.untiltNorm_prod_pow_pow_le_sup (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {j : S →+* WittVector p O} (hd : IsDistinguished Vp (j (C.definingEquation p))) {ι : Type*}
    (H : Finset ι) (g : ι → S)
    (M : ℕ) (a : ι → S) (hP : (∏ i, C.coord i ^ C.α i) ^ M - ∑ h ∈ H, a h * g h ∈ Ideal.span {C.definingEquation p}) :
    untiltNorm Vp (j (C.definingEquation p)) (j (∏ i, C.coord i ^ C.α i)) ^ M ≤ H.sup fun h => untiltNorm Vp (j (C.definingEquation p)) (j (g h)) := by
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp
  obtain ⟨-, hmul, hadd, -, hz, h1, -⟩ := hN _ hd
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 hP
  have e : (∏ i, C.coord i ^ C.α i) ^ M = ∑ h ∈ H, a h * g h + w * C.definingEquation p := by
    rw [hw]; ring
  rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_pow Vp hd, ← map_pow, e, map_add, map_mul]
  refine (hadd _ _).trans (max_le ?_ ?_)
  · rw [map_sum]
    refine (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall.untiltNorm_sum_le_sup Vp hN hd H _).trans (Finset.sup_mono_fun fun h _ => ?_)
    rw [map_mul, hmul]
    exact mul_le_of_le_one_left (zero_le) (h1 _)
  · rw [hmul, (hz _).2 (Ideal.subset_span rfl), mul_zero]
    exact zero_le

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.UntiltNormBounds.untiltNorm_prod_coord_pow_lt_one (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {j : S →+* WittVector p O} {τ : Fin n → O} (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C j τ)
    (hd : IsDistinguished Vp (j (C.definingEquation p))) (r₀ : ℕ) (γ : Fin n → ℕ) (hγ : ∀ i, r₀ * γ i = C.α i) :
    untiltNorm Vp (j (C.definingEquation p)) (j (∏ i, C.coord i ^ γ i)) < 1 := by
  have e : (∏ i, C.coord i ^ γ i) ^ r₀ = ∏ i, C.coord i ^ C.α i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, mul_comm, hγ i]
  have h2 : untiltNorm Vp (j (C.definingEquation p)) (j (∏ i, C.coord i ^ γ i)) ^ r₀ < 1 := by
    rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_pow Vp hd, ← map_pow, e,
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_map_prod_coord_pow_exponent Vp C hd j τ (fun i hi => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_lift_coord Vp hL hd i hi)]
    exact hL.2.2
  by_contra hge
  exact absurd (one_le_pow₀ (n := r₀) (not_lt.1 hge)) (not_le.2 h2)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.UntiltNormBounds
