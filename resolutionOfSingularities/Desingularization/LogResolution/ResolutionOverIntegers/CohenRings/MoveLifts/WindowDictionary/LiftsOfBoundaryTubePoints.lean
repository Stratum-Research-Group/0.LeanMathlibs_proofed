import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.BallRepresentatives
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace BallRepresentatives

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.ChartNormPowEqSupGenerators : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ)
  (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop)
  (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ I' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K, yy.A.IsStable I' →
  ∀ R ∈ yy.tiltData.T.Fb.X, (1 : yy.tiltData.Kb) ∉ pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π R →
    ∃ Ach : Subalgebra kb yy.tiltData.Kb, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart Ach ∧ R ∈ spec Ach ∧ spec Ach ⊆ yy.tiltData.T.Fb.X ∧
      ∃ (d : ℕ) (T : Finset yy.tiltData.Kb), 0 < d ∧ (∀ f ∈ T, f ∈ Ach) ∧
        IsCosupportedIn (spec Ach) (fun R' => spanIn R' (T : Set yy.tiltData.Kb)) (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) ∧
        ∀ (ζ : yy.A.Point) (z : TubeTiltPoint Vp yy.A) (τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb yy.tiltData.Kb) (wb : LocalSeminorm kb yy.tiltData.Kb), ζ ∈ yy.A.F.tube yy.A.space →
      LiesOverSeminormPoint z.1 ζ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltPointRestriction.IsRestriction yy.ib z.1 τ → τ.LiesOver wb → wb ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube yy.tiltData.T.Fb (spec Ach) →
          yy.A.idealNorm I' ζ ^ d = ⨆ f ∈ T, wb.v f

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.ExistsLiftOfBoundaryTubePoint : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ)
  (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop)
  (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ I' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K, yy.A.IsStable I' →
  ∀ wb ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube yy.tiltData.T.Fb yy.tiltData.T.Fb.X, ∃ (ζ : yy.A.Point) (z : TubeTiltPoint Vp yy.A) (τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb yy.tiltData.Kb),
    ζ ∈ yy.A.F.tube yy.A.space ∧ LiesOverSeminormPoint z.1 ζ ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltPointRestriction.IsRestriction yy.ib z.1 τ ∧ τ.LiesOver wb ∧ 0 < yy.A.idealNorm I' ζ

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.LiftSeminormMemBoundaryTube : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ)
  (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop)
  (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ I' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K, yy.A.IsStable I' →
  ∀ (ζ : yy.A.Point) (z : TubeTiltPoint Vp yy.A) (τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb yy.tiltData.Kb) (wb : LocalSeminorm kb yy.tiltData.Kb), ζ ∈ yy.A.F.tube yy.A.space →
      LiesOverSeminormPoint z.1 ζ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltPointRestriction.IsRestriction yy.ib z.1 τ → τ.LiesOver wb → wb ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube yy.tiltData.T.Fb yy.tiltData.T.Fb.X

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.HomogeneousComponentNormLe : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ)
  (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop)
  (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ I' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K, yy.A.IsStable I' →
  ∀ (J : IdealSheaf kb yy.tiltData.Kb) (d : ℕ), 0 < d → IsCoherentIdeal yy.tiltData.T.Fb.X J →
    IsCosupportedIn yy.tiltData.T.Fb.X J (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) →
    (∀ (ζ : yy.A.Point) (z : TubeTiltPoint Vp yy.A) (τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb yy.tiltData.Kb) (wb : LocalSeminorm kb yy.tiltData.Kb), ζ ∈ yy.A.F.tube yy.A.space →
      LiesOverSeminormPoint z.1 ζ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltPointRestriction.IsRestriction yy.ib z.1 τ → τ.LiesOver wb → yy.A.idealNorm I' ζ ^ d = idealNorm yy.tiltData.T.Fb.X J wb) →
    ∀ (Ach : Subalgebra kb yy.tiltData.Kb) (L : Finset (Fin (j + yy.tiltData.r) → ℤ)) (fl : (Fin (j + yy.tiltData.r) → ℤ) → yy.tiltData.Kb)
      (w : LocalSeminorm kb yy.tiltData.Kb), Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart Ach → yy.tiltData.T.Fb.G.IsHomogeneous Ach → spec Ach ⊆ yy.tiltData.T.Fb.X →
      (∀ l ∈ L, fl l ∈ Ach ∧ fl l ∈ yy.tiltData.T.Fb.G.pc l) → (∀ R ∈ spec Ach, ∑ l ∈ L, fl l ∈ J R) →
      w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube yy.tiltData.T.Fb (spec Ach) → ∀ l ∈ L, w.v (fl l) ≤ idealNorm yy.tiltData.T.Fb.X J w

end BallRepresentatives

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
