import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.CoherenceOfLiftIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SupremumLiftsOfBallConstantIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.CompletedRadiusPredicates
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
universe u
namespace LiftedIdealNormBounds
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltSncPrincipalIffOfMoveRefinement

def IsBallConstantIdeal {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
    {Λ : Type u} [CommRing Λ] {m : ℕ} (t : Fin m → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
    (V : PointSpace Λ KV) (Tv J : IdealSheaf Λ KV) : Prop :=
  IsCoherentIdeal V J ∧ F.G.IsHomogeneousIdeal V J ∧ IsCosupportedIn V J (pullback F.X F.π) ∧
    ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, ∀ Q ∈ boundaryPoints (Vp := Vp) (t := t) F V,
      InBall (p := p) (π := pullback F.X F.π) (U := V) (AlgHom.id Λ KV) P Q (untiltIdealNorm V Tv P).toNNReal true →
      untiltIdealNorm V J Q = untiltIdealNorm V J P

def ExistsDescendedIdealNormPow (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop :=
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om omD : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om omD → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ omD,
  ∀ J : IdealSheaf Λ KV, IsBallConstantIdeal Vp t F V Tv J →
    ∃ (d : ℕ) (Jb : IdealSheaf kb yy.tiltData.Kb), 1 ≤ d ∧ IsCoherentIdeal yy.tiltData.T.Fb.X Jb ∧ yy.tiltData.T.Fb.G.IsHomogeneousIdeal yy.tiltData.T.Fb.X Jb ∧
      IsCosupportedIn yy.tiltData.T.Fb.X Jb (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) ∧
      ∀ (P : UntiltPoint Vp Λ yy.tiltData.Kh t) (τ : TiltPoint Vp kb yy.tiltData.Kb), yy.tiltData.T.Corresponds P τ →
        untiltIdealNorm yy.tiltData.T.F.X (liftIdeal yy J) P ^ d = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltSncPrincipalIffOfMoveRefinement.idealNorm yy.tiltData.T.Fb.X Jb τ

def ExtendedIdealNormEqRestriction (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop :=
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om omD : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om omD → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ omD,
  ∀ J : IdealSheaf Λ KV, IsBallConstantIdeal Vp t F V Tv J →
    ∀ (P' : UntiltPoint Vp Λ yy.tiltData.Kh t) (P : UntiltPoint Vp Λ KV t) (τ : TiltPoint Vp kb yy.tiltData.Kb), P ∈ boundaryPoints (Vp := Vp) (t := t) F V →
      UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P → yy.tiltData.T.Corresponds P' τ → untiltIdealNorm yy.tiltData.T.F.X (liftIdeal yy J) P' = untiltIdealNorm V J P

def PolynomialBoundAtEveryBase (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] : Prop :=
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) (red : Λ →+* kb) {e m : ℕ}
    (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) (hB : FrobeniusLiftBase Λ p kb red s t φ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.IsConstantOnPolydiscsOfCompletedRadius Vp Λ kb hB

end LiftedIdealNormBounds
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
