import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.UntiltIdealNormExtendedIdealSheaf
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] {red : Λ →+* kb} {m : ℕ} {t : Fin m → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {eqv : PointSpace Λ KV → Prop} {V : PointSpace Λ KV}
  {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

theorem untiltIdealNorm_liftIdeal_eq_and_strictNormalCrossings_iff (hstd : TiltStandingHypotheses Vp red F eqv V Tv r₀ om om) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om)
    {I J : IdealSheaf Λ KV} (hJ : IsMonomialRadiusStable F om V Tv V J) {P : UntiltPoint Vp Λ KV t} {P' : UntiltPoint Vp Λ yy.tiltData.Kh t}
    (hP : P ∈ boundaryPoints (Vp := Vp) (t := t) F V) (hr : UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P)
    (hP' : P' ∈ boundaryPoints (Vp := Vp) (t := t) yy.tiltData.T.F yy.tiltData.T.F.X)
    (hC : (∃ R ∈ normalizedBlowup V I, IsCenter P R) ∧ ∃ R ∈ normalizedBlowup yy.tiltData.T.F.X (liftIdeal yy I), IsCenter P' R)
    (hL : ∀ R ∈ normalizedBlowup V I, IsCenter P R → ∀ R' ∈ normalizedBlowup yy.tiltData.T.F.X (liftIdeal yy I), IsCenter P' R' →
      (IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R ↔ IsStrictNormalCrossingsPrincipal (pullback yy.tiltData.T.F.X yy.tiltData.T.F.π) R') ∧
      (IsPrincipalAt (pullback V J) R ↔ IsPrincipalAt (pullback yy.tiltData.T.F.X (liftIdeal yy J)) R')) :
    untiltIdealNorm yy.tiltData.T.F.X (liftIdeal yy J) P' = untiltIdealNorm V J P ∧
    ((∀ R ∈ normalizedBlowup V I, IsCenter P R → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R ∧ IsPrincipalAt (pullback V J) R) ↔
      ∀ R ∈ normalizedBlowup yy.tiltData.T.F.X (liftIdeal yy I), IsCenter P' R →
        IsStrictNormalCrossingsPrincipal (pullback yy.tiltData.T.F.X yy.tiltData.T.F.π) R ∧ IsPrincipalAt (pullback yy.tiltData.T.F.X (liftIdeal yy J)) R) := by
  refine ⟨LiftNormAndSncPrincipalTransfer.untiltIdealNorm_liftIdeal_eq hstd yy hJ hP hr hP', ?_⟩
  obtain ⟨⟨R0, hR0, c0⟩, ⟨R1, hR1, c1⟩⟩ := hC
  constructor
  · intro h R hR c
    have e := hL R0 hR0 c0 R hR c
    obtain ⟨s, pr⟩ := h R0 hR0 c0
    exact ⟨e.1.1 s, e.2.1 pr⟩
  · intro h R hR c
    have e := hL R hR c R1 hR1 c1
    obtain ⟨s, pr⟩ := h R1 hR1 c1
    exact ⟨e.1.2 s, e.2.2 pr⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
