import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.TiltChartForm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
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

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace GeometricCenterFiber

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ}
  {om : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.GeometricCenterFiber.exists_rep_ringHom_of_corresponds_on_tiltChart [IsLocalRing Λ] [CharP kb p] (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) [FaithfulSMul kb yy.tiltData.Kb]
    (hPt : ValuativePointProperties kb)
    (hB : ChartAxioms kb) (hVa : VarietyProperties kb) (hI : IdealSheafProperties kb) (P : UntiltPoint Vp Λ KV t) (hP : P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.boundaryPoints (Vp := Vp) (t := t) F V)
    (Pk : UntiltPoint Vp Λ yy.tiltData.Kh t) (hr : UntiltPointRestriction.IsRestriction yy.tiltData.ι Pk P) (i : yy.D.ι) (τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb yy.tiltData.Kb)
    (jk : (yy.prod.tiltChart i).S →+* WittVector p O) (τc : (yy.prod.tiltChart i).S →+* O)
    (hj : (yy.prod.tiltChart i).IsChartLift Vp Pk jk) (ht : (yy.prod.tiltChart i).IsChartForm Vp τ τc)
    (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds Vp (yy.prod.tiltChart i).C jk τc) :
    ∃ (z : TubeTiltPoint Vp yy.A) (φ : yy.D.A i →+* O), BallRepresentatives.Represents yy τ z ∧ yy.dict.lies z ⟨P, hP⟩ ∧ yy.D.A i ≤ z.1.R ∧
      (∀ f (hf : f ∈ yy.D.A i) (h : f ∈ z.1.R), z.1.η ⟨f, h⟩ = algebraMap O (FractionRing O) (φ ⟨f, hf⟩)) ∧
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
    exists_point_ringHom_lift_of_liesOver yy w' ⟨hwX, hπ, R', ⟨hR'X, hR'Z⟩, hc'⟩ i R' hR'X hR'Z hc' hR's τ' hov'
  refine ⟨z, φ, ⟨τ', w', hrs, hov', fun J hJ w hτw => ?_⟩, ?_, hAz, fun f hf h => hη ⟨f, hf⟩ h,
    fun y hy hy' s hs => ?_, hβ⟩
  · refine idealNorm_eq_of_eq_on_chart hPt yy.tiltData.T.Fb.var hJ hR'X hR's hc' (fun x hx => ?_) (fun x hx => ?_)
    · rw [hτw.1]; exact ht.1 ⟨x, hx⟩
    · obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective ((yy.prod.tiltChart i).ιb ⟨x, hx⟩)
      rw [hτw.2, hov'.2]
      exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_tiltAffineRing_eq_of_isChartForm Vp _ τ τc ht ⟨x, hx⟩ s hs).trans
        (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_tiltAffineRing_eq_of_isChartForm Vp _ τ' τc ht' ⟨x, hx⟩ s hs).symm
  · exact (yy.lies_eq z ⟨P, hP⟩).2 ⟨Pk, τ', hr, hrs, yy.prod.tiltChart i, hDC, jk, τc, hj, ht', hc⟩
  · obtain ⟨hsub', -, hη'⟩ := ht'
    have e1 := hyφ y hy hy' (hsub' ⟨y, hy⟩)
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.inj (e1.trans (hη' ⟨y, hy⟩ s hs))

end GeometricCenterFiber

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.GeometricCenterFiber in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.fiberRepsSameReductionOnChart : BallRepresentatives.ExistsLiftsSameReductionOfSameGeometricCenter.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy P P₁ P₂ R τ₁ τ₂ hP hr₁ hr₂ hR hS
    hc₁ hc₂
  classical
  obtain ⟨⟨e0, s0, φ0, hB⟩, -, -, -, -, -, hAC, -⟩ := id hstd
  have : FaithfulSMul kb yy.tiltData.Kb :=
    (faithfulSMul_iff_algebraMap_injective kb yy.tiltData.Kb).2 (algebraMap kb yy.tiltData.Kb).injective
  have hPtΛ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB
  have hBk := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.chartAxioms kb
  have hVak := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.varietyProperties kb
  have hIk := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.idealSheafProperties kb
  have hPtk := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.valuativePointProperties kb
  obtain ⟨D₁, hD₁, j₁, τc₁, hj₁, ht₁, hcr₁⟩ := hc₁
  obtain ⟨D₂, hD₂, j₂, τc₂, hj₂, ht₂, hcr₂⟩ := hc₂
  obtain ⟨i, τc₁', ht₁'⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.GeometricCenterFiber.exists_tiltChart_isChartForm yy hPtk hD₁ ht₁
  have hDC := yy.prod.tiltChart_mem i
  obtain ⟨j₁', hj₁'⟩ := (ProductChartLift.exists_isChartLift_iff_exists_isChartForm yy.tiltData _ hDC _ hD₁ P₁ τ₁ ⟨j₁, τc₁, hj₁, ht₁, hcr₁⟩).2 ⟨τc₁', ht₁'⟩
  obtain ⟨hDR, j₂', hj₂'⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.GeometricCenterFiber.isChartLift_of_sameGeometricCenter yy.tiltData.T.toSelf hPtΛ hB hAC hDC hR hS hj₁' hD₂ hj₂
  obtain ⟨τc₂', ht₂'⟩ := (ProductChartLift.exists_isChartLift_iff_exists_isChartForm yy.tiltData _ hDC _ hD₂ P₂ τ₂ ⟨j₂, τc₂, hj₂, ht₂, hcr₂⟩).1 ⟨j₂', hj₂'⟩
  obtain ⟨k₁, σ₁, hk₁j, hk₁t, hk₁c⟩ := yy.tiltData.T.indep _ hD₁ _ hDC P₁ τ₁ ⟨j₁, τc₁, hj₁, ht₁, hcr₁⟩
    ⟨j₁', hj₁'⟩ ⟨τc₁', ht₁'⟩
  obtain ⟨k₂, σ₂, hk₂j, hk₂t, hk₂c⟩ := yy.tiltData.T.indep _ hD₂ _ hDC P₂ τ₂ ⟨j₂, τc₂, hj₂, ht₂, hcr₂⟩
    ⟨j₂', hj₂'⟩ ⟨τc₂', ht₂'⟩
  obtain ⟨z₁, φ₁, hRep₁, hlies₁, hA₁, hη₁, hy₁, hβ₁⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.GeometricCenterFiber.exists_rep_ringHom_of_corresponds_on_tiltChart yy hPtk hBk hVak hIk P hP P₁ hr₁ i τ₁ k₁ σ₁ hk₁j hk₁t hk₁c
  obtain ⟨z₂, φ₂, hRep₂, hlies₂, hA₂, hη₂, hy₂, hβ₂⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.GeometricCenterFiber.exists_rep_ringHom_of_corresponds_on_tiltChart yy hPtk hBk hVak hIk P hP P₂ hr₂ i τ₂ k₂ σ₂ hk₂j hk₂t hk₂c
  refine ⟨z₁, z₂, i, hRep₁, hRep₂, hlies₁, hlies₂, ?_⟩
  obtain ⟨P0, hP0c, hP0, -⟩ := yy.prod.hh_pol i
  have hres : ∀ y (_ : y ∈ (yy.prod.tiltChart i).Rb) (hy' : yy.ib y ∈ yy.D.A i),
      Vp.v (φ₁ ⟨yy.ib y, hy'⟩ - φ₂ ⟨yy.ib y, hy'⟩) < 1 := by
    intro y hy hy'
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective ((yy.prod.tiltChart i).ιb ⟨y, hy⟩)
    rw [hy₁ y hy hy' s hs, hy₂ y hy hy' s hs]
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.GeometricCenterFiber.valuation_chartForm_sub_lt_one_of_sameGeometricCenter hS hDR hk₁j hk₂j hk₁c hk₂c s
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.GeometricCenterFiber.sameReductionOn_of_valuation_sub_lt_one (yy.D.A i) z₁.1 z₂.1 hA₁ hA₂ φ₁ φ₂ hη₁ hη₂
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.GeometricCenterFiber.sub_mem_of_sub_mem_on_productChart yy.ib yy.prod.β (yy.prod.tiltChart i).Rb (yy.prod.hh i) (yy.D.A i) (yy.prod.A_eq i) P0 hP0c hP0
      φ₁ φ₂ (ProductChartLift.ltOneIdeal Vp) hres hβ₁ hβ₂)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
