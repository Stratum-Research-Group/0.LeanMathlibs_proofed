import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.TeichmullerSpanConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LiftMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.WittResidue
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

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.DistinguishedConstantCoeff.normOne (Vp : PerfectCompleteValuation p O) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.NormEqOneIffIsUnitConstantCoeff Vp := by
  intro k K K' _ _ _ _ _ m t π U c ι Q j τ hQ a s hs
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.seminorm_eq_untiltNorm_lift (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) hQ a s hs]
  rw [show ((untiltNorm Vp Q.ξ (j s) : NNReal) : ℝ) = 1 ↔ untiltNorm Vp Q.ξ (j s) = 1 by exact_mod_cast Iff.rfl]
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.untiltNorm_eq_one_iff Vp Q.dist, Ne, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.wittResidue_eq_zero_iff,
    ← WittVector.constantCoeff_apply]
  constructor
  · intro h
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.isUnit_of_not_mem_maximalIdeal Vp h
  · intro hu hlt
    obtain ⟨u, hu'⟩ := hu
    have h1 : Vp.v (u : O) * Vp.v ((u⁻¹ : Oˣ) : O) = 1 := by
      rw [← Vp.v.map_mul, Units.mul_inv, Vp.v.map_one]
    have h2 := Vp.le_one ((u⁻¹ : Oˣ) : O)
    rw [hu'] at h1
    have : Vp.v (WittVector.constantCoeff (j s)) * Vp.v ((u⁻¹ : Oˣ) : O) < 1 :=
      (mul_le_of_le_one_right' h2).trans_lt hlt
    rw [h1] at this
    exact lt_irrefl _ this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.DistinguishedConstantCoeff
