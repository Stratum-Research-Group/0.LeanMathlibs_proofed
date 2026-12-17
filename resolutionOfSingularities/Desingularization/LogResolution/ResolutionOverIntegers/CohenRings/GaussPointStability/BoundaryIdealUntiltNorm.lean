import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SupNormOnBallPowers
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.BallLiftNearness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedBallOfOpenBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedMoveBoundaryNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SchwarzUntiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChartIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MoveReflexivity
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem seminorm_chartElement_eq_untiltNorm (hCy : UntiltFieldIsValued V) {π : IdealSheaf k K} {U : PointSpace k K} {c : ZariskiChart p π U} {Q : UntiltPoint V k K' t}
    {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (hl : IsChartLift c (IsScalarTower.toAlgHom k K K') Q j τ)
    (a : c.A) (s : c.S) (hs : Ideal.Quotient.mk _ s = c.fch.ι a) :
    Q.seminorm (chartElement (K' := K') c a) = (untiltNorm V (j (c.C.definingEquation p)) (j s) : ℝ) := by
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_congr_of_span_eq V (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.span_lift_definingEquation_eq_span_untiltGenerator hCy hl) (j s)]
  have e := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.seminorm_eq_untiltNorm_lift hCy hl a s hs
  simp only [IsScalarTower.coe_toAlgHom'] at e
  exact e

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization
