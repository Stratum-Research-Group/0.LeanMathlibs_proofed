import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.UniformizerUnitsAlongLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.NearPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.TeichmullerSpanConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.CommonPointData
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnitsAlongLifts end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnitsAlongLifts

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltRing UntiltField UntiltFieldIsValued untiltNorm)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnitsAlongLifts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartRingLift

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.existsUnitTransitions_of_existsCommonCenter (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.ExistsPointCentredAt Vp) (hS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.ExistsCommonCenterOfChartLifts (p := p) (O := O)) (hN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.NormEqOneIffIsUnitConstantCoeff Vp) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.ExistsUnitTransitions Vp Λ kb := by
  intro red mt t K₀ KV _ _ _ _ _ _ _ _ l FV TD ek F₀ N X' V KY _ _ G h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hPt
    hZx i i' D hnu
  obtain ⟨φ, hφ0, hφ1, hcen⟩ := hC h11 kb KY h12 (G.A i) (G.chart i) D.R D.sp _
    (uniformizer_ne_zero G i D.R D.sp D.hi) hnu
  obtain ⟨Q, jQ, τQ, j₁, τ₁, j₂, τ₂, hQ, hLQ, hRQ, hvQ, hL₁, hConstCoeffClose, hdV, hv₁, hL₂, hR₂, hv₂⟩ :=
    hPt i i' D.R D.hi D.hi' D.sp D.sp' φ hφ0 hφ1
  obtain ⟨Rz, hz₁, hz₂, hzv, hzf₁, hzf₂⟩ :=
    hS Λ K₀ KV kb red t F₀ N X' V Vp h7 h8 h9 h10 h11 h13 _ _ Q j₁ τ₁ j₂ τ₂ hQ hL₁ hL₂
  have hgi : ((⟨G.πA i, D.hi (G.πA i).2⟩ : D.R) : KY) = G.πA i := rfl
  have hgi' : ((⟨G.πA i, D.hi (G.πA i).2⟩ : D.R) : KY) = G.πA i' := by
    show (G.πA i : KY) = G.πA i'
    rw [coe_uniformizer, coe_uniformizer]
  have hSC' := ChartLiftSeminorm.valuation_constantCoeff_sub_lt_one_of_isNear (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp _ _ _ j₁ τ₁ hL₁.2.1) hConstCoeffClose
  have U₁ : ∀ d : (G.L i).doubleChart.zc.A, Q.seminorm (d : KV) = 1 →
      IsUnit (D.u (ofChartAlgebra p (G.L i).doubleChart.zc (G.L i).doubleChart.P.J (G.L i).doubleChart.P.numUnmatched d)) := fun d hd => by
    have := isUnit_of_liftsAlong_of_isUnit_constantCoeff G i D.R D.hi _ hgi D.u D.hu φ hφ1 hcen jQ j₁ hSC' hRQ _
      ((hN Λ KV KV t _ V (G.L i).tauData.c (AlgHom.id Λ KV) Q j₁ τ₁ hL₁ (toTauSubalgebra _ d) _ (mk_symm_liftElement_eq _ d)).mp hd)
    rwa [RingEquiv.apply_symm_apply, ← ofAlgebra_eq_ofChartRing_liftElement] at this
  have U₂ : ∀ d : (G.L i').doubleChart.zc.A, Q.seminorm (d : KV) = 1 →
      IsUnit (D.u' (ofChartAlgebra p (G.L i').doubleChart.zc (G.L i').doubleChart.P.J (G.L i').doubleChart.P.numUnmatched d)) := fun d hd => by
    have := isUnit_of_liftsAlong_of_isUnit_constantCoeff G i' D.R D.hi' _ hgi' D.u' D.hu' φ hφ1 hcen j₂ j₂ (fun s => by simp) hR₂ _
      ((hN Λ KV KV t _ V (G.L i').tauData.c (AlgHom.id Λ KV) Q j₂ τ₂ hL₂ (toTauSubalgebra _ d) _ (mk_symm_liftElement_eq _ d)).mp hd)
    rwa [RingEquiv.apply_symm_apply, ← ofAlgebra_eq_ofChartRing_liftElement] at this
  have mem₁ : ∀ s : (G.L i).doubleChart.zc.A, (s : KV) ∈ Rz := fun s => le_of_mem_spec hz₁ (toTauSubalgebra _ s).2
  have mem₂ : ∀ s : (G.L i').doubleChart.zc.A, (s : KV) ∈ Rz := fun s => le_of_mem_spec hz₂ (toTauSubalgebra _ s).2
  have hpi₁ := (G.L i).tauData.c.pi Rz hz₁
  refine ⟨fun s₂ => ?_, fun s₁ => ?_, fun k => ?_, ?_⟩
  · obtain ⟨s, d, hd1, hsd⟩ := hzf₁ _ (mem₂ s₂)
    exact ⟨toZariskiSubalgebra _ s, toZariskiSubalgebra _ d, U₁ (toZariskiSubalgebra _ d) hd1, hsd⟩
  · obtain ⟨s, d, hd1, hsd⟩ := hzf₂ _ (mem₁ s₁)
    exact ⟨toZariskiSubalgebra _ s, toZariskiSubalgebra _ d, U₂ (toZariskiSubalgebra _ d) hd1, hsd⟩
  · have hnz : (1 : KV) ∉ pullback X'.F.X X'.F.π Rz := by
      intro h1m
      rw [hpi₁] at h1m
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp h1m
      have hg := hL₁.1 _ (∏ c, (G.L i).tauData.c.xA c ^ (G.L i).tauData.c.C.α c).2
      have hv := seminorm_eq_one_of_mul_eq_one Q Rz hzv hg.1 hg.2 r.2 (by rw [← hr, Algebra.smul_def]; rfl)
      exact not_isUnit_constantCoeff_map_prod_of_isLift Vp _ j₁ τ₁ hL₁.2.1
        ((hN Λ KV KV t _ V (G.L i).tauData.c (AlgHom.id Λ KV) Q j₁ τ₁ hL₁ _ _ (UntiltChartLift.toQuotient_prod_coordinate_pow_exponent _).symm).mp hv)
    obtain ⟨s₁, d₁, hd, hs, he⟩ := hZx i i' Rz hz₁ hz₂ hnz k
    exact ⟨s₁, d₁, U₁ _ (seminorm_eq_one_of_isUnitIn Q Rz hzv hd), U₁ _ (seminorm_eq_one_of_isUnitIn Q Rz hzv hs), he⟩
  · have hp₁ := (G.L i).doubleChart.zc.pi Rz ((G.L i).hA ▸ hz₁)
    have hp₂ := (G.L i').doubleChart.zc.pi Rz ((G.L i').hA ▸ hz₂)
    have h2m : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement (G.L i').doubleChart.zc (∏ v, (G.L i').doubleChart.zc.xA v ^ (G.L i').doubleChart.zc.C.α v) ∈ pullback FV.X FV.π Rz := by
      rw [hp₂]; exact Submodule.subset_span rfl
    rw [hp₁] at h2m
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp h2m
    obtain ⟨s, d, hd1, hsd⟩ := hzf₁ _ r.2
    refine ⟨toZariskiSubalgebra _ s, toZariskiSubalgebra _ d, U₁ (toZariskiSubalgebra _ d) hd1, ?_⟩
    rw [← hr, Algebra.smul_def]
    show (r : KV) * _ * (d : KV) = _ * (s : KV)
    rw [← hsd]
    ring

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations
