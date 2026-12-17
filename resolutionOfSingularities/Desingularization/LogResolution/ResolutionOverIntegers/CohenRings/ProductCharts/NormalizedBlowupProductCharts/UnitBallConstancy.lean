import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.UnitBallLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.RestrictionToNormalizedBlowupPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.NormalizeIntegral
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] {red : Λ →+* kb} {m : ℕ} {t : Fin m → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {eqv : PointSpace Λ KV → Prop}
  {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

theorem isConstOnUnitBall_normalizedBlowup_iff_liftIdeal (hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties Λ) (hstd : TiltStandingHypotheses Vp red F eqv V Tv r₀ om om)
    (yy : TiltFrame Vp Λ kb red F V Tv r₀ om)
    {I J : IdealSheaf Λ KV} (hI : IsMonomialRadiusStable F om V Tv V I) (hJ : IsMonomialRadiusStable F om V Tv V J)
    {P : UntiltPoint Vp Λ KV t} {P' : UntiltPoint Vp Λ yy.tiltData.Kh t} (hP : P ∈ boundaryPoints (Vp := Vp) (t := t) F V)
    (hr : UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P) (hτ : ∃ τ : TiltPoint Vp kb yy.tiltData.Kb, yy.tiltData.T.Corresponds P' τ)
    (hP' : P' ∈ boundaryPoints (Vp := Vp) (t := t) yy.tiltData.T.F yy.tiltData.T.F.X)
    (hsnc : ∀ R ∈ normalizedBlowup V I, IsCenter P R → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) :
    IsConstOnUnitBall F (normalizedBlowup V I) V J P ↔
      IsConstOnUnitBall yy.tiltData.T.F (normalizedBlowup yy.tiltData.T.F.X (liftIdeal yy I)) yy.tiltData.T.F.X (liftIdeal yy J) P' :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.LiftConstOnBlowupTransfer.isConstOnUnitBall_iff_liftIdeal hstd yy hJ hP hr hP'
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.LiftConstOnBlowupTransfer.exists_isRestriction_inUnitBall_of_inUnitBall hstd yy hr
      (fun R' hR' _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.LiftConstOnBlowupTransfer.exists_mem_normalizedBlowup_dominated yy.tiltData.ι V I yy.tiltData.T.F.X hR'))
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.exists_lift_inUnitBall_of_normalizedBlowupProperties hN hstd yy I hI P P' hP hr hτ hP' hsnc)

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization
