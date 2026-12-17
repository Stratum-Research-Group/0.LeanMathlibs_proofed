import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.TiltChartRadius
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

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ}
  {om : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusParameterExpansion.exists_radiusCoord_eq_tiltFieldEmbedding (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) (i : yy.D.ι) (m : Fin (yy.D.CA i).m) :
    ∃ y ∈ (yy.prod.tiltChart i).Rb, (yy.D.CA i).θ m = yy.ib y := by
  obtain ⟨eφ, hE, σc, xb, G, -, -, hθ, -⟩ := yy.prod.coord i
  refine ⟨xb (σc (Sum.inr (Sum.inl (Fin.cast (yy.D.dimN i).1 m)))), (xb _).2, ?_⟩
  rw [hθ]
  simp

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusParameterExpansion.TwoLeInitialRadius : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ}
  (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ)
  (om : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t), TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → 2 ≤ r₀

end TorusParameterExpansion

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusParameterExpansion in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.ballMoves_of_chartBallEstimate (h2 : TwoLeInitialRadius.{u}) (h : ChartFormsCloseOfBall.{u}) : BallRepresentatives.BallRepsConnectedByMovesAndTorusUnits.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy P Q r τ τ' hPi hBall hC1 hC2
  classical
  have hr2 : 2 ≤ r₀ := h2 p O Vp Λ kb red t KV F eqv V Tv r₀ om hstd
  have : FaithfulSMul kb yy.tiltData.Kb :=
    (faithfulSMul_iff_algebraMap_injective kb yy.tiltData.Kb).2 (algebraMap kb yy.tiltData.Kb).injective
  have hBk := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.chartAxioms kb
  have hVak := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.varietyProperties kb
  have hIk := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.idealSheafProperties kb
  have hPtk := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.valuativePointProperties kb
  obtain ⟨D₁, hD₁, j₁, τc₁, hj₁, ht₁, hcr₁⟩ := hC1
  obtain ⟨i, σ0, hσ0⟩ := GeometricCenterFiber.exists_tiltChart_isChartForm yy hPtk hD₁ ht₁
  have hDC := yy.prod.tiltChart_mem i
  obtain ⟨k0, hk0⟩ := (ProductChartLift.exists_isChartLift_iff_exists_isChartForm yy.tiltData _ hDC _ hD₁ P τ ⟨j₁, τc₁, hj₁, ht₁, hcr₁⟩).2 ⟨σ0, hσ0⟩
  obtain ⟨k, σ, hkj, hkt, hkc⟩ := yy.tiltData.T.indep _ hD₁ _ hDC P τ ⟨j₁, τc₁, hj₁, ht₁, hcr₁⟩ ⟨k0, hk0⟩ ⟨σ0, hσ0⟩
  obtain ⟨σ', hσ', hlog, hall⟩ :=
    h p O Vp Λ kb red t KV F eqv V Tv r₀ om hstd yy i P Q r τ τ' k σ hPi hBall hkj hkt hkc hC2
  obtain ⟨z, φ, hRep, hv, hy, hβ⟩ := exists_tubeTiltPoint_represents_of_isChartForm yy hPtk hBk hVak hIk i τ σ hkt
  obtain ⟨z', φ', hRep', hv', hy', hβ'⟩ := exists_tubeTiltPoint_represents_of_isChartForm yy hPtk hBk hVak hIk i τ' σ' hσ'
  obtain ⟨-, ⟨e, hxs, hxe⟩, -⟩ := ProductChartLift.compatible_of_mem_charts yy.tiltData hDC
  have hxl : ∀ a, (yy.prod.tiltChart i).ιb ((yy.prod.tiltChart i).XRb (e a)) = Ideal.Quotient.mk _ ((yy.prod.tiltChart i).C.coord (e a)) :=
    fun a => (yy.prod.tiltChart i).hXb _ (by rw [hxs]; exact Finset.mem_map_of_mem _ (Finset.mem_univ a))
  obtain ⟨hexs, hφX, hφT⟩ := apply_torusCoord_radius_eq_of_tiltChart yy i φ σ hy e _ hxs hxl (fun a => (hxe a).2)
  obtain ⟨-, hφX', -⟩ := apply_torusCoord_radius_eq_of_tiltChart yy i φ' σ' hy' e _ hxs hxl (fun a => (hxe a).2)
  have hr : 2 ≤ yy.D.r₀ := by rw [yy.r₀_eq]; exact hr2
  obtain ⟨hx0, hx1⟩ := hkt.2.1
  have hTn : Vp.v (φ ⟨yy.D.T, yy.D.T_mem i⟩) ^ yy.D.r₀ = Vp.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt (yy.prod.tiltChart i).C σ) := by
    rw [← map_pow, hφT]
  have hT0 : φ ⟨yy.D.T, yy.D.T_mem i⟩ ≠ 0 := by
    intro h0
    apply hx0
    rw [← hφT, h0, zero_pow (by omega)]
  have hT1 : Vp.v (φ ⟨yy.D.T, yy.D.T_mem i⟩) < 1 := by
    by_contra hc
    push Not at hc
    have := one_le_pow₀ (n := yy.D.r₀) hc
    rw [hTn] at this
    exact absurd hx1 (not_lt.mpr this)
  have hres0 : ∀ y (_ : y ∈ (yy.prod.tiltChart i).Rb) (hy0 : yy.ib y ∈ yy.D.A i),
      φ' ⟨yy.ib y, hy0⟩ - φ ⟨yy.ib y, hy0⟩ ∈ closedBallIdeal Vp (Vp.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt (yy.prod.tiltChart i).C σ)) := by
    intro y hyR hy0
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective ((yy.prod.tiltChart i).ιb ⟨y, hyR⟩)
    rw [hy y hyR hy0 s hs, hy' y hyR hy0 s hs]
    exact hall s
  obtain ⟨P0, hP0c, hP0, -⟩ := yy.prod.hh_pol i
  have hres := GeometricCenterFiber.sub_mem_of_sub_mem_on_productChart yy.ib yy.prod.β (yy.prod.tiltChart i).Rb (yy.prod.hh i) (yy.D.A i) (yy.prod.A_eq i) P0
    hP0c hP0 φ' φ _ hres0 hβ' hβ
  refine ⟨z, z', hRep, hRep', reflTransGen_openMove_or_torusMove_of_close yy i z z' φ φ' hv hv' hT0 hT1 hr (fun a => ?_) (fun a => ?_)
    (fun m => ?_) (fun x => hTn ▸ hres x)⟩
  · rw [hφX a]
    intro h0
    apply hx0
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt]
    exact Finset.prod_eq_zero (Finset.mem_univ _) (by
      rw [h0, zero_pow]
      exact (Nat.one_le_iff_ne_zero.mp ((yy.prod.tiltChart i).C.α_pos _ (hexs _))))
  · rw [hφX a, hφX' a, hTn]
    exact hlog _ (hexs _)
  · obtain ⟨y, hyR, hθ⟩ := exists_radiusCoord_eq_tiltFieldEmbedding yy i m
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective ((yy.prod.tiltChart i).ιb ⟨y, hyR⟩)
    have hs' : (⟨_, radiusCoord_mem_chartAlgebra yy.D i m⟩ : yy.D.A i) = ⟨yy.ib y, hθ ▸ radiusCoord_mem_chartAlgebra yy.D i m⟩ := Subtype.ext hθ
    rw [hs', hy y hyR _ s hs, hy' y hyR _ s hs, hTn]
    exact hall s

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
