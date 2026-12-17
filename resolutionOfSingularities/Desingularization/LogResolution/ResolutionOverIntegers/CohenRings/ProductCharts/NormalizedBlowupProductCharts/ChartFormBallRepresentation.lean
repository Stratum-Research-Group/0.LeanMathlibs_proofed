import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.FiberRepresentativeReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.MoveConnectivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.BallRepresentatives
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.CongruenceAndNearness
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

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

namespace TorusParameterExpansion

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusParameterExpansion.ChartFormsCloseOfBall : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ (i : yy.D.ι) (P Q : UntiltPoint Vp Λ yy.tiltData.Kh t) (r : ℝ) (τ τ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb yy.tiltData.Kb)
    (k : (yy.prod.tiltChart i).S →+* WittVector p O) (σ : (yy.prod.tiltChart i).S →+* O),
    yy.tiltData.T.IsUniformizerNorm P r → yy.tiltData.T.InClosedBall P Q r → (yy.prod.tiltChart i).IsChartLift Vp P k →
    (yy.prod.tiltChart i).IsChartForm Vp τ σ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds Vp (yy.prod.tiltChart i).C k σ → yy.tiltData.T.Corresponds Q τ' →
    ∃ σ' : (yy.prod.tiltChart i).S →+* O, (yy.prod.tiltChart i).IsChartForm Vp τ' σ' ∧
      (∀ l ∈ (yy.prod.tiltChart i).C.xs, Vp.v (σ' ((yy.prod.tiltChart i).C.coord l) - σ ((yy.prod.tiltChart i).C.coord l)) ≤
        Vp.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt (yy.prod.tiltChart i).C σ) * Vp.v (σ ((yy.prod.tiltChart i).C.coord l))) ∧
      ∀ s, Vp.v (σ' s - σ s) ≤ Vp.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt (yy.prod.tiltChart i).C σ)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ}
  {om : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusParameterExpansion.exists_tubeTiltPoint_represents_of_isChartForm [IsLocalRing Λ] [CharP kb p] (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) [FaithfulSMul kb yy.tiltData.Kb]
    (hPt : ValuativePointProperties kb) (hB : ChartAxioms kb) (hVa : VarietyProperties kb) (hI : IdealSheafProperties kb) (i : yy.D.ι) (τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb yy.tiltData.Kb)
    (τc : (yy.prod.tiltChart i).S →+* O) (ht : (yy.prod.tiltChart i).IsChartForm Vp τ τc) :
    ∃ (z : TubeTiltPoint Vp yy.A) (φ : yy.D.A i →+* O), BallRepresentatives.Represents yy τ z ∧
      (∀ x : yy.D.A i, HasValue Vp z.1 x (φ x)) ∧
      (∀ (y : yy.tiltData.Kb) (hy : y ∈ (yy.prod.tiltChart i).Rb) (hy' : yy.ib y ∈ yy.D.A i) (s : (yy.prod.tiltChart i).S),
        Ideal.Quotient.mk _ s = (yy.prod.tiltChart i).ιb ⟨y, hy⟩ → φ ⟨yy.ib y, hy'⟩ = τc s) ∧
      (∀ (b : Fin yy.prod.N1) (hb : yy.prod.β b ∈ yy.D.A i), φ ⟨yy.prod.β b, hb⟩ = 0) := by
  have := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation Vp
  have hDC := yy.prod.tiltChart_mem i
  obtain ⟨τ', w', ht', hov', hw'⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_mem_boundaryTube_of_isChartForm Vp yy.tiltData.T.toSelf hB hVa hI hPt hDC ht
  obtain ⟨hwX, hπ, R', ⟨hR's, hR'Z⟩, hc'⟩ := hw'
  have hR'X : R' ∈ yy.tiltData.T.Fb.X := (yy.tiltData.T.chRb _ hDC).2.1 hR's
  obtain ⟨z, φ, hrs, hAz, hη, hyφ, hβ⟩ :=
    GeometricCenterFiber.exists_point_ringHom_lift_of_liesOver yy w' ⟨hwX, hπ, R', ⟨hR'X, hR'Z⟩, hc'⟩ i R' hR'X hR'Z hc' hR's τ' hov'
  refine ⟨z, φ, ⟨τ', w', hrs, hov', fun J hJ w hτw => ?_⟩, fun x => ⟨hAz x.2, hη x (hAz x.2)⟩,
    fun y hy hy' s hs => ?_, hβ⟩
  · refine GeometricCenterFiber.idealNorm_eq_of_eq_on_chart hPt yy.tiltData.T.Fb.var hJ hR'X hR's hc' (fun x hx => ?_) (fun x hx => ?_)
    · rw [hτw.1]; exact ht.1 ⟨x, hx⟩
    · obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective ((yy.prod.tiltChart i).ιb ⟨x, hx⟩)
      rw [hτw.2, hov'.2]
      exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_tiltAffineRing_eq_of_isChartForm Vp _ τ τc ht ⟨x, hx⟩ s hs).trans
        (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_tiltAffineRing_eq_of_isChartForm Vp _ τ' τc ht' ⟨x, hx⟩ s hs).symm
  · obtain ⟨hsub', -, hη'⟩ := ht'
    have e1 := hyφ y hy hy' (hsub' ⟨y, hy⟩)
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.inj (e1.trans (hη' ⟨y, hy⟩ s hs))

end TorusParameterExpansion

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
