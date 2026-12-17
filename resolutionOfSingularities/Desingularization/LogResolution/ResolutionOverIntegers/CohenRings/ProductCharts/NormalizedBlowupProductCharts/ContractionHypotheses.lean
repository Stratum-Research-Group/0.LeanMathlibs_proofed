import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.LiftsOfBoundaryTubePoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.IntegralClosureOfProductChart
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

namespace BallRepresentatives.RestrictedVariables

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.RestrictedVariables.ExistsStablePresentationTranslatingVars : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ I' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K, yy.A.IsStable I' →
  ∀ R'' ∈ yy.A.F.X, ∃ (i : yy.D.ι) (q : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation kb yy.A.K) (e : Fin yy.prod.N1 → Fin q.N)
    (G : Matrix (Fin yy.prod.N1) (Fin yy.prod.N1) yy.A.K),
    R'' ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (yy.D.A i) ∧ Function.Injective e ∧
    (∀ x : yy.tiltData.Kb, q.τ (yy.ib x) = MvPowerSeries.C (yy.ib x)) ∧
    (∀ b, q.τ (yy.prod.β b) = MvPowerSeries.C (yy.prod.β b) +
      ∑ l, MvPowerSeries.C (G b l) * MvPowerSeries.X (e l)) ∧
    (∀ b l, G b l ∈ R'' ∧ ∃ x : yy.tiltData.Kb, yy.ib x = G b l) ∧ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn R'' G.det ∧ q.PreservesSubalgebra R'' ∧
    ∀ f ∈ I' R'', Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R'' (I' R'')) (q.τ f)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.RestrictedVariables.ContractionLocallyFinitelyGenerated : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ I' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K, yy.A.IsStable I' →
  ∀ R ∈ yy.tiltData.T.Fb.X, (1 : yy.tiltData.Kb) ∉ pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π R →
    ∃ Ach : Subalgebra kb yy.tiltData.Kb, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart Ach ∧ R ∈ spec Ach ∧ spec Ach ⊆ yy.tiltData.T.Fb.X ∧
      ∃ T : Finset yy.tiltData.Kb, (∀ f ∈ T, f ∈ Ach) ∧
        IsCosupportedIn (spec Ach) (fun R' => spanIn R' (T : Set yy.tiltData.Kb)) (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) ∧
        ∀ R'' ∈ yy.A.F.X, ∀ Rb ∈ spec Ach, (1 : yy.tiltData.Kb) ∉ pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π Rb →
          (∀ x ∈ Rb, yy.ib x ∈ R'') →
          (∀ x ∈ Rb, ¬ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn Rb x → ¬ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn R'' (yy.ib x)) →
          (∀ t ∈ T, yy.ib t ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R'' (I' R'')) ∧
          ∀ x : yy.tiltData.Kb, yy.ib x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R'' (I' R'') →
            yy.ib x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R'' (yy.ib '' (T : Set yy.tiltData.Kb))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.RestrictedVariables.LiftCenterContainsTiltCenter : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ (ζ : yy.A.Point) (z : TubeTiltPoint Vp yy.A) (τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb yy.tiltData.Kb) (wb : LocalSeminorm kb yy.tiltData.Kb), ζ ∈ yy.A.F.tube yy.A.space →
    LiesOverSeminormPoint z.1 ζ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltPointRestriction.IsRestriction yy.ib z.1 τ → τ.LiesOver wb →
    ∀ Rb ∈ yy.tiltData.T.Fb.X, wb.IsCentredAt Rb → ∀ R'' ∈ yy.A.F.X, ζ.HasCenterOn R'' → ∀ x ∈ Rb, yy.ib x ∈ R''

end BallRepresentatives.RestrictedVariables

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
