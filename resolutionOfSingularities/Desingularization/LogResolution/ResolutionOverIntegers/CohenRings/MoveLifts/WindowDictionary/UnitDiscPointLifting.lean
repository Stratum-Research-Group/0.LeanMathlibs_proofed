import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.CentersInNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace LiftConstOnBlowupTransfer

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] {red : Λ →+* kb} {m : ℕ} {t : Fin m → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {eqv : PointSpace Λ KV → Prop} {V : PointSpace Λ KV}
  {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

theorem isConstOnUnitBall_iff_liftIdeal (hstd : TiltStandingHypotheses Vp red F eqv V Tv r₀ om om) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om)
    {I J : IdealSheaf Λ KV} (hJ : IsMonomialRadiusStable F om V Tv V J) {P : UntiltPoint Vp Λ KV t} {P' : UntiltPoint Vp Λ yy.tiltData.Kh t}
    (hP : P ∈ boundaryPoints (Vp := Vp) (t := t) F V) (hr : UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P)
    (hP' : P' ∈ boundaryPoints (Vp := Vp) (t := t) yy.tiltData.T.F yy.tiltData.T.F.X)
    (hDn : ∀ Q' : UntiltPoint Vp Λ yy.tiltData.Kh t, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.InUnitBall (pullback yy.tiltData.T.F.X yy.tiltData.T.F.π) (normalizedBlowup yy.tiltData.T.F.X (liftIdeal yy I)) P' Q' →
      ∃ Q : UntiltPoint Vp Λ KV t, UntiltPointRestriction.IsRestriction yy.tiltData.ι Q' Q ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.InUnitBall (pullback F.X F.π) (normalizedBlowup V I) P Q)
    (hUp : ∀ Q : UntiltPoint Vp Λ KV t, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.InUnitBall (pullback F.X F.π) (normalizedBlowup V I) P Q →
      ∃ Q' : UntiltPoint Vp Λ yy.tiltData.Kh t, UntiltPointRestriction.IsRestriction yy.tiltData.ι Q' Q ∧
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.InUnitBall (pullback yy.tiltData.T.F.X yy.tiltData.T.F.π) (normalizedBlowup yy.tiltData.T.F.X (liftIdeal yy I)) P' Q') :
    IsConstOnUnitBall F (normalizedBlowup V I) V J P ↔
      IsConstOnUnitBall yy.tiltData.T.F (normalizedBlowup yy.tiltData.T.F.X (liftIdeal yy I)) yy.tiltData.T.F.X (liftIdeal yy J) P' := by
  have hLiftNormEq := untiltIdealNorm_liftIdeal_eq hstd yy hJ hr hP.1.2.2.1 hP'.1.2.2.1
  constructor
  · intro hc Q' hQ'
    obtain ⟨Q, hrQ, hQ⟩ := hDn Q' hQ'
    rw [untiltIdealNorm_liftIdeal_eq hstd yy hJ hrQ (exists_isCenter_of_inUnitBall hQ) (exists_isCenter_of_inUnitBall hQ'), hLiftNormEq]
    exact hc Q hQ
  · intro hc Q hQ
    obtain ⟨Q', hrQ, hQ'⟩ := hUp Q hQ
    rw [← untiltIdealNorm_liftIdeal_eq hstd yy hJ hrQ (exists_isCenter_of_inUnitBall hQ) (exists_isCenter_of_inUnitBall hQ'), ← hLiftNormEq]
    exact hc Q' hQ'

end

end LiftConstOnBlowupTransfer

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
