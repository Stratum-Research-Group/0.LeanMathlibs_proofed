import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ConstantCoefficientBounds
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.ChartFormBallRepresentation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SeminormOnPrincipalSpans
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartFormOfSamePoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CorrespondenceDistance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartCorrespondenceTheorems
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

namespace ChartFormCorrespondence

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}

section
variable {Λ kb K Kb : Type u} [CommRing Λ] [Field kb] {mt : ℕ} {t : Fin mt → Λ}
  [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ChartFormCorrespondence.uniformizer_seminorm_eq_of_isChartLift (hPt : ValuativePointProperties Λ) {jj : ℕ} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPairWithChartBasis Vp Λ K kb Kb t jj) {D D' : DoubleChart p Λ K kb Kb}
    (hD : D ∈ T.ch) (hD' : D' ∈ T.ch) {P : UntiltPoint Vp Λ K t} {j : D.S →+* WittVector p O}
    {j' : D'.S →+* WittVector p O} (hj : D.IsChartLift Vp P j) (hj' : D'.IsChartLift Vp P j') :
    P.seminorm ((D.πR : D.R) : K) = P.seminorm ((D'.πR : D'.R) : K) := by
  obtain ⟨w, hw⟩ := untiltPointHasSeminorm Λ t K p O Vp (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) P
  obtain ⟨-, hDX, hgen⟩ := T.chR D hD
  obtain ⟨-, hDX', hgen'⟩ := T.chR D' hD'
  obtain ⟨R, hRs, hc⟩ := hPt.cen_ex (A := D.R) (w := w) (fun x hx => by rw [hw.1]; exact hj.1 ⟨x, hx⟩)
    (fun f hf => by rw [hw.2]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_affineRing_le_one_of_isChartLift Vp D P j hj ⟨f, hf⟩)
  have hRX : R ∈ T.F.X := hDX hRs
  have hR' : R ∈ spec D'.R :=
    GeometricCenterFiber.mem_spec_affineRing_of_isCenter hPt T.F.var hDX' hj' hRX ((ExistsDescentOfBallConstTiltIdeal.isCenter_iff_center_of_liesOver hw R).2 hc)
  have hg : ((D.πR : D.R) : K) ∈ R := ExistsDescentOfBallConstTiltIdeal.le_of_mem_spec hRs D.πR.2
  have hg' : ((D'.πR : D'.R) : K) ∈ R := ExistsDescentOfBallConstTiltIdeal.le_of_mem_spec hR' D'.πR.2
  have hspan : spanIn R {((D.πR : D.R) : K)} = spanIn R {((D'.πR : D'.R) : K)} := by
    rw [← hgen R hRs, hgen' R hR']
  have h1 : ((D'.πR : D'.R) : K) ∈ spanIn R {((D.πR : D.R) : K)} := by
    rw [hspan]; exact Submodule.subset_span (Set.mem_singleton _)
  have h2 : ((D.πR : D.R) : K) ∈ spanIn R {((D'.πR : D'.R) : K)} := by
    rw [← hspan]; exact Submodule.subset_span (Set.mem_singleton _)
  rw [← hw.2, ← hw.2]
  exact le_antisymm (ExistsDescentOfBallConstTiltIdeal.seminorm_le_of_mem_spanIn_singleton hc hg' h2) (ExistsDescentOfBallConstTiltIdeal.seminorm_le_of_mem_spanIn_singleton hc hg h1)

end

end ChartFormCorrespondence

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ChartFormCorrespondence in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ChartFormCorrespondence.chartFormsCloseOfBall : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusParameterExpansion.ChartFormsCloseOfBall.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy i P Q r τ τ' k σ hPi hB hk hσ hc hQ
  classical
  obtain ⟨⟨e0, s0, φ0, hB0⟩, -, -, -, -, -, hAC, -⟩ := id hstd
  have hPtΛ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB0
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp
  have hDC := yy.prod.tiltChart_mem i
  have hcU : (yy.prod.tiltChart i).Corresponds Vp P τ := ⟨k, σ, hk, hσ, hc⟩
  obtain ⟨D0, hD0, j0, j0', hj0, hj0', hsc, hdV⟩ := hB
  obtain ⟨τc0, hτc0⟩ := (ProductChartLift.exists_isChartLift_iff_exists_isChartForm yy.tiltData D0 hD0 _ hDC P τ hcU).1 ⟨j0, hj0⟩
  obtain ⟨j1, σ0, hj1, hσ0, hc0⟩ := yy.tiltData.T.indep _ hDC D0 hD0 P τ hcU ⟨j0, hj0⟩ ⟨τc0, hτc0⟩
  have hc0' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds Vp D0.C j0 σ0 := corresponds_of_isChartLift hj1 hj0 hc0
  obtain ⟨-, ⟨τ₀, hL0⟩, hd0, -, -⟩ := id hj0
  obtain ⟨-, ⟨τ₀', hL0'⟩, hd0', -, -⟩ := id hj0'
  obtain ⟨D1, hD1, jl, hjl, rfl⟩ := hPi
  have hr : (untiltNorm Vp (jl (D1.C.definingEquation p)) (jl (∏ i, D1.C.coord i ^ D1.C.α i)) : ℝ) = Vp.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt D0.C σ0) := by
    rw [← (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_uniformizer_of_isChartLift Vp D1 P jl hjl).1, uniformizer_seminorm_eq_of_isChartLift hPtΛ yy.tiltData.T.toSelf hD1 hD0 hjl hj0,
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_uniformizer_of_isChartLift Vp D0 P j0 hj0).1, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart.untiltNorm_prod_pow_exponent_of_isLift Vp hN D0.C j0 τ₀ hL0 hd0,
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PolynomialCorrespondence.valuation_prod_pow_eq_boundaryMonomialAt Vp hN hL0 hd0 hc0']
  obtain ⟨jτ, hT, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsUniqueTeichmullerLift (p := p) (O := O) D0.n D0.S D0.C σ0
  have htp : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTiltPoint Vp D0.C σ0 := hσ0.2.1
  obtain ⟨hLτ, hdτ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.teichmullerLiftIsChartLift Vp D0.n D0.S D0.C σ0 jτ htp hT
  obtain ⟨hsc1, hd1⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltCorrespondence.correspondenceIffNearTeichmullerLift Vp D0.n D0.S hAC D0.C j0 jτ τ₀ σ0 hL0 hd0 htp hT).1 hc0'
  have hlt : Vp.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt D0.C σ0) < 1 := htp.2
  have hdV' : chartDistance Vp D0.C j0 j0' ≤ Vp.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt D0.C σ0) := by exact_mod_cast (hdV.trans_eq hr)
  have htri := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceDistanceOfSameCenter.chartDistance_le_max Vp (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltCorrespondence.distIsSymmetricUltrametric Vp D0.n D0.S) hAC hLτ hL0 hL0' hdτ hd0 hsc1 hsc
    (hd1.trans_lt hlt) (hdV'.trans_lt hlt)
  have hcQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds Vp D0.C j0' σ0 :=
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltCorrespondence.correspondenceIffNearTeichmullerLift Vp D0.n D0.S hAC D0.C j0' jτ τ₀' σ0 hL0' hd0' htp hT).2
      ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceDistanceOfSameCenter.isNear_trans Vp hd0 hd0' hsc1 hsc, htri.trans (max_le hd1 hdV')⟩
  have hQU0 : D0.Corresponds Vp Q τ := ⟨j0', σ0, hj0', hσ0, hcQ⟩
  obtain ⟨kQ, hkQ⟩ := (ProductChartLift.exists_isChartLift_iff_exists_isChartForm yy.tiltData _ hDC D0 hD0 Q τ hQU0).2 ⟨σ, hσ⟩
  obtain ⟨D3, hD3, j3, σ3, hj3, hσ3, hc3⟩ := hQ
  obtain ⟨σ'0, hσ'0⟩ := (ProductChartLift.exists_isChartLift_iff_exists_isChartForm yy.tiltData _ hDC D3 hD3 Q τ' ⟨j3, σ3, hj3, hσ3, hc3⟩).1 ⟨kQ, hkQ⟩
  obtain ⟨k1, s1, hk1, hs1, hc1⟩ := yy.tiltData.T.indep D0 hD0 _ hDC Q τ hQU0 ⟨kQ, hkQ⟩ ⟨σ, hσ⟩
  obtain ⟨k2, s2, hk2, hs2, hc2⟩ :=
    yy.tiltData.T.indep D3 hD3 _ hDC Q τ' ⟨j3, σ3, hj3, hσ3, hc3⟩ ⟨kQ, hkQ⟩ ⟨σ'0, hσ'0⟩
  have hs1σ : s1 = σ := eq_of_isChartForm hσ hs1
  rw [hs1σ] at hc1
  have hc2' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds Vp (yy.prod.tiltChart i).C k1 s2 := corresponds_of_isChartLift hk2 hk1 hc2
  obtain ⟨-, ⟨τq, hLq⟩, hdq, -, -⟩ := id hk1
  exact ⟨s2, hs2, fun l hl => seminorm_sub_coord_le_mul hAC hLq hdq hc1 hc2' l hl, fun s => valuation_sub_le_boundaryMonomialAt_of_corresponds hLq hdq hc1 hc2' s⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
