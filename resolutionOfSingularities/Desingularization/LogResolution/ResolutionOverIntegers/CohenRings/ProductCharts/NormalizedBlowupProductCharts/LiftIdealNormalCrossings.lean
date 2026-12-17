import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.StrictNormalCrossingsPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.LiftedBlowupCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.PrincipalityAlongPolynomialLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.LiftedBlowupPullback
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.HomogeneousBlowupNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.NormalizedBlowupCenters
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.SncAlongPolynomialLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.NormAndSncPrincipalTransfer
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] {red : Λ →+* kb} {m : ℕ} {t : Fin m → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {eqv : PointSpace Λ KV → Prop}
  {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

theorem isStrictNormalCrossingsPrincipal_and_isPrincipalAt_iff_lift (hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties Λ) (hstd : TiltStandingHypotheses Vp red F eqv V Tv r₀ om om)
    (yy : TiltFrame Vp Λ kb red F V Tv r₀ om)
    {I J : IdealSheaf Λ KV} (hI : IsMonomialRadiusStable F om V Tv V I) (hJ : IsMonomialRadiusStable F om V Tv V J)
    {P : UntiltPoint Vp Λ KV t} {P' : UntiltPoint Vp Λ yy.tiltData.Kh t} (hP : P ∈ boundaryPoints (Vp := Vp) (t := t) F V)
    (hr : UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P) (hP' : P' ∈ boundaryPoints (Vp := Vp) (t := t) yy.tiltData.T.F yy.tiltData.T.F.X) :
    ∀ R ∈ normalizedBlowup V I, IsCenter P R → ∀ R' ∈ normalizedBlowup yy.tiltData.T.F.X (liftIdeal yy I), IsCenter P' R' →
      (IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R ↔ IsStrictNormalCrossingsPrincipal (pullback yy.tiltData.T.F.X yy.tiltData.T.F.π) R') ∧
      (IsPrincipalAt (pullback V J) R ↔ IsPrincipalAt (pullback yy.tiltData.T.F.X (liftIdeal yy J)) R') :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.isStrictNormalCrossingsPrincipal_iff_and_isPrincipalAt_iff yy (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.centerOnLiftedBlowupIsPolynomialLocalization hstd yy) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.pullbackExtendsToLiftedBlowup yy)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.isNoetherianLocalOnHomogeneousBlowups_of_tiltFrame hstd yy hN) Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.isSncAtIffAlongPolynomialLocalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.isPrincipalIffAlongPolynomialLocalization hI hJ hP hr hP'

theorem untiltIdealNorm_liftIdeal_eq_and_isStrictNormalCrossingsPrincipal_iff (hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties Λ) (hstd : TiltStandingHypotheses Vp red F eqv V Tv r₀ om om)
    (yy : TiltFrame Vp Λ kb red F V Tv r₀ om)
    {I J : IdealSheaf Λ KV} (hI : IsMonomialRadiusStable F om V Tv V I) (hJ : IsMonomialRadiusStable F om V Tv V J)
    {P : UntiltPoint Vp Λ KV t} {P' : UntiltPoint Vp Λ yy.tiltData.Kh t} (hP : P ∈ boundaryPoints (Vp := Vp) (t := t) F V)
    (hr : UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P) (hτ : ∃ τ : TiltPoint Vp kb yy.tiltData.Kb, yy.tiltData.T.Corresponds P' τ)
    (hP' : P' ∈ boundaryPoints (Vp := Vp) (t := t) yy.tiltData.T.F yy.tiltData.T.F.X) :
    untiltIdealNorm yy.tiltData.T.F.X (liftIdeal yy J) P' = untiltIdealNorm V J P ∧
    ((∀ R ∈ normalizedBlowup V I, IsCenter P R → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R ∧ IsPrincipalAt (pullback V J) R) ↔
      ∀ R ∈ normalizedBlowup yy.tiltData.T.F.X (liftIdeal yy I), IsCenter P' R →
        IsStrictNormalCrossingsPrincipal (pullback yy.tiltData.T.F.X yy.tiltData.T.F.π) R ∧ IsPrincipalAt (pullback yy.tiltData.T.F.X (liftIdeal yy J)) R) :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.untiltIdealNorm_liftIdeal_eq_and_strictNormalCrossings_iff hstd yy hJ hP hr hP' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.exists_isCenter_normalizedBlowup_of_corresponds hstd yy hI hP hr hτ hP')
    (isStrictNormalCrossingsPrincipal_and_isPrincipalAt_iff_lift hN hstd yy hI hJ hP hr hP')

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization
