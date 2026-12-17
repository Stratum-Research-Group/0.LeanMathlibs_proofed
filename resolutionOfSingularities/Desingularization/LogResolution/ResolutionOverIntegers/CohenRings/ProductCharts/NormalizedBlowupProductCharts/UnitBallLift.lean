import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.CongruentWittLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.SncAlongPolynomialLocalization
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] {red : Λ →+* kb} {m : ℕ} {t : Fin m → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {eqv : PointSpace Λ KV → Prop} {V : PointSpace Λ KV}
  {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

theorem exists_lift_inUnitBall_of_normalizedBlowupProperties [FaithfulSMul Λ KV] (hN : NormalizedBlowupProperties Λ) (hstd : TiltStandingHypotheses Vp red F eqv V Tv r₀ om om)
    (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) (I : IdealSheaf Λ KV) (hI : IsMonomialRadiusStable F om V Tv V I)
    (P : UntiltPoint Vp Λ KV t) (P' : UntiltPoint Vp Λ yy.tiltData.Kh t) (hP : P ∈ boundaryPoints (Vp := Vp) (t := t) F V)
    (hr : UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P) (hτ : ∃ τ : TiltPoint Vp kb yy.tiltData.Kb, yy.tiltData.T.Corresponds P' τ)
    (hP' : P' ∈ boundaryPoints (Vp := Vp) (t := t) yy.tiltData.T.F yy.tiltData.T.F.X)
    (hsnc : ∀ R ∈ normalizedBlowup V I, IsCenter P R → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R)
    (Q : UntiltPoint Vp Λ KV t) (hQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.InUnitBall (pullback F.X F.π) (normalizedBlowup V I) P Q) :
    ∃ Q' : UntiltPoint Vp Λ yy.tiltData.Kh t, UntiltPointRestriction.IsRestriction yy.tiltData.ι Q' Q ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.InUnitBall (pullback yy.tiltData.T.F.X yy.tiltData.T.F.π) (normalizedBlowup yy.tiltData.T.F.X (liftIdeal yy I)) P' Q' :=
  exists_lift_inUnitBall_of_normalizedBlowupProperties_of_descends Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.boundaryMonomialDescendsAlongPolynomialLocalization hN hstd yy I hI P P' hP hr hτ hP' hsnc Q hQ

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization
