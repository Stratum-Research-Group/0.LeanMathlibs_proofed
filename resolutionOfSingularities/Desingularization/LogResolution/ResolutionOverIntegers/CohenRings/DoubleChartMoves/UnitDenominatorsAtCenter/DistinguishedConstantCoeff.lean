import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.TeichmullerSpanConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LiftMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.DistinguishedConstantCoeff

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.DistinguishedConstantCoeff.prod_pow_dvd_constantCoeff {n : ℕ} {S : Type*} [CommRing S] (V : PerfectCompleteValuation p O) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S)
    (j : S →+* WittVector p O) (τ : Fin n → O) (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ) :
    (∏ i, τ i ^ C.α i) ∣ WittVector.constantCoeff (j (∏ i, C.coord i ^ C.α i)) := by
  rw [map_prod, map_prod]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  rw [map_pow, map_pow]
  by_cases hi : i ∈ C.xs
  · obtain ⟨w, -, e⟩ := hj.1 i hi
    refine pow_dvd_pow_of_dvd ?_ _
    rw [e, map_mul, WittVector.constantCoeff_apply (x := WittVector.teichmuller p (τ i)),
      WittVector.teichmuller_coeff_zero]
    exact dvd_mul_right _ _
  · rw [C.α_zero i hi, pow_zero, pow_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.DistinguishedConstantCoeff.constantCoeff_natCast_eq_zero : WittVector.constantCoeff ((p : ℕ) : WittVector p O) = 0 := by
  rw [map_natCast, CharP.cast_eq_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.DistinguishedConstantCoeff.constantCoeffDistinguishedMemSpan (Vp : PerfectCompleteValuation p O) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.ConstantCoeffDistinguishedMemSpan Vp := by
  intro k K K' _ _ _ _ _ m t π U c ι Q j τ hQ x hx
  have hspan := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.span_lift_definingEquation_eq_span_untiltGenerator (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) hQ
  rw [← hspan, Ideal.mem_span_singleton'] at hx
  obtain ⟨z, rfl⟩ := hx
  rw [Ideal.mem_span_singleton, map_mul]
  refine Dvd.dvd.mul_left ?_ _
  have hd := prod_pow_dvd_constantCoeff Vp c.C j τ hQ.2.1
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.definingEquation Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial
  rw [map_sub, map_mul, map_sub, map_mul, map_natCast j, constantCoeff_natCast_eq_zero, zero_sub]
  exact (Dvd.dvd.mul_right hd _).neg_right

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.DistinguishedConstantCoeff
