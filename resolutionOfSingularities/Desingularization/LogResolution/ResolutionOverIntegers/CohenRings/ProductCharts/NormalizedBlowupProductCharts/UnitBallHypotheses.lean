import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ProductPullbackNormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TiltingSncComparison
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ProductChartsOfBoundaryVariety
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.PresentationFamilies
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.PowerMatchedWindowDictionary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltFrame
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPair
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ExcellenceHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

def comapInclusion {k Kb K : Type u} [Field k] [Field Kb] [Algebra k Kb] [Field K] [Algebra k K] (ib : Kb →ₐ[k] K)
    (R' : Subalgebra k K) : R'.comap ib →+* R' :=
  ((ib.comp (R'.comap ib).val).codRestrict R' (fun x => x.2)).toRingHom

def TiltNormAgreementIffSeminormEq (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O]
  [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [CharP kb p]
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ)
  (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop)
  (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ (Ib Jb : IdealSheaf kb yy.tiltData.Kb), IsCoherentIdeal yy.tiltData.T.Fb.X Ib → IsCosupportedIn yy.tiltData.T.Fb.X Ib (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) →
    IsCoherentIdeal yy.tiltData.T.Fb.X Jb → IsCosupportedIn yy.tiltData.T.Fb.X Jb (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) →
  ∀ (ζ : yy.A.Point) (z : TubeTiltPoint Vp yy.A) (τ : TiltPoint Vp kb yy.tiltData.Kb), ζ ∈ yy.A.F.tube yy.A.space → LiesOverSeminormPoint z.1 ζ →
    TiltPointRestriction.IsRestriction yy.ib z.1 τ →
    ((∃ Rb, IsCenterOfTiltPointIn (normalizedBlowup yy.tiltData.T.Fb.X Ib) τ Rb ∧ IsSncAt (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) Rb) →
      ((∀ (τ' : TiltPoint Vp kb yy.tiltData.Kb) (w wb : LocalSeminorm kb yy.tiltData.Kb), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.InTiltUnitBall (V := Vp) (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π)
          (normalizedBlowup yy.tiltData.T.Fb.X Ib) τ τ' → τ.LiesOver w → τ'.LiesOver wb →
          idealNorm yy.tiltData.T.Fb.X Jb wb = idealNorm yy.tiltData.T.Fb.X Jb w) ↔
        yy.A.IsDominatedAt (prodPullbackIdeal yy Ib) (prodPullbackIdeal yy Jb) ζ))

theorem of_forall_fFiniteCharPos (h : ∀ (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb], TiltNormAgreementIffSeminormEq kb) : ProductPullbackUnitBallIffDominated.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy
  exact h kb p O Vp Λ red t KV F eqv V Tv r₀ om hstd yy

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def IsUnitBallPoint (Vp : PerfectCompleteValuation p O) {k K : Type u} [Field k] [Field K] [Algebra k K]
    (π : IdealSheaf k K) (R : Subalgebra k K) (z : TiltPoint Vp k K) (φ : R →+* FractionRing O) : Prop :=
  ∃ hR : R ≤ z.R, ∃ ϖ : O, Vp.v ϖ < 1 ∧
    (∀ f ∈ π R, z.seminorm f ≤ (Vp.v ϖ : ℝ)) ∧ (∀ f : R, (f : K) ∈ π R → (fractionNorm Vp (φ f) : ℝ) ≤ (Vp.v ϖ : ℝ)) ∧
    (∀ f : R, (fractionNorm Vp (φ f - z.η (Subalgebra.inclusion hR f)) : ℝ) ≤ (Vp.v ϖ : ℝ)) ∧
    ∀ f : R, (f : K) ∈ boundaryMonoid π R → (fractionNorm Vp (φ f - z.η (Subalgebra.inclusion hR f)) : ℝ) < z.seminorm f
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm
