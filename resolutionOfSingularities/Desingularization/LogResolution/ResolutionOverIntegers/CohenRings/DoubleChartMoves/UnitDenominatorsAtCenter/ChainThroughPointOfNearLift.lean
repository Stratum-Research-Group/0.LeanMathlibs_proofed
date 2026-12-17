import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.CommonPointData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.IdealNormLiftMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.CommonTiltBasePoint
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
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChainThroughPoint

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltRing UntiltField UntiltFieldIsValued untiltNorm)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChainThroughPoint.existsChainThroughPoint_of_existsLiftNear (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p]
    (hBR : SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.ExistsCommonTubePointOfMovedLift Vp Λ kb := by
  intro hQuotHomogChartIsChart red mt t K₀ KV _ _ _ _ _ _ _ _ l FV TD ek F₀ N X' V KY _ _ G _ _ _ _ _ _ hN hF0 hBase hk hAC _ hS
    hU hGL hCh i i' R hi hi' hsp hsp' φ hφ0 hφ1
  have hπ : (⟨G.πA i', hi' (G.πA i').2⟩ : R) = ⟨G.πA i, hi (G.πA i).2⟩ := by
    apply Subtype.ext
    show ((G.πA i' : KY)) = (G.πA i : KY)
    rw [(G.hπA i').2, (G.hπA i).2]
    simp only [SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, G.hXA]
  obtain ⟨P, j, τ, j', τ', hP, hj, hj', hn, hr, hr'⟩ := hU i i' R hi hi' hsp hsp' φ hφ0 hφ1
  have hM := hGL i i' R hi hi' hsp hsp' φ hφ0 hφ1 P j τ j' τ' hP hj hj' hn hr
  set φ₁ : G.A i →+* O := φ.comp (Subalgebra.inclusion hi).toRingHom with hφ₁
  set φ₂ : G.A i' →+* O := φ.comp (Subalgebra.inclusion hi').toRingHom with hφ₂
  have e₁ : φ₁ (G.πA i) = φ ⟨G.πA i, hi (G.πA i).2⟩ := rfl
  have e₂ : φ₂ (G.πA i') = φ ⟨G.πA i, hi (G.πA i).2⟩ := by
    show φ ⟨G.πA i', hi' (G.πA i').2⟩ = _
    rw [hπ]
  have hn' : Vp.v (∏ c, τ' c ^ (G.L i').tauData.c.C.α c) = Vp.v (φ ⟨G.πA i, hi (G.πA i).2⟩) := by
    have u1 := idealNormEqLiftMonomialNorm Vp F₀ N X' V hS (G.L i).tauData.c P j τ hP hj
    have u2 := idealNormEqLiftMonomialNorm Vp F₀ N X' V hS (G.L i').tauData.c P j' τ' hP hj'
    rw [hn]
    exact NNReal.coe_injective (u2.symm.trans u1)
  obtain ⟨jb₁, Q₁, jQ₁, τQ₁, hmv₁, hd₁, hQ₁, hjQ₁, hsim₁, hrQ₁, hnQ₁⟩ :=
    hCh i φ₁ (by rw [e₁]; exact hφ0) (by rw [e₁]; exact hφ1) P j τ hP hj (by rw [e₁]; exact hn) hr
  obtain ⟨jb₂, Q₂, jQ₂, τQ₂, hmv₂, hd₂, hQ₂, hjQ₂, hsim₂, hrQ₂, hnQ₂⟩ :=
    hCh i' φ₂ (by rw [e₂]; exact hφ0) (by rw [e₂]; exact hφ1) P j' τ' hP hj' (by rw [e₂]; exact hn'.symm) hr'
  obtain ⟨Qb, τb, j'', τ'', hb₁, hb₂⟩ := CommonBasePoint.exists_common_tilt_point_isLiftOf Λ K₀ KV hBR kb red t F₀ N X' V Vp hN hk hAC (G.L i).tauData
    (G.L i').tauData P j τ j' τ' (fun c => φ₁ (G.bY i c)) jb₁ hj hj' hmv₁ hd₁
  obtain ⟨hsc, hdv⟩ := hM jb₁ jb₂ hmv₁ hmv₂ hd₁ hd₂ Qb τb j'' τ'' hb₁ hb₂
  obtain ⟨j₁, τ₁, hl, hsc', hdv'⟩ := hQuotHomogChartIsChart K₀ KV p kb red t F₀ N X' V O Vp hN hF0 hBase hk hAC hS _ _ _ _ (G.L i).tauData
    (G.L i').tauData P Q₁ Q₂ j jQ₁ τ τQ₁ j' jQ₂ τ' τQ₂ _ _ jb₁ jb₂ j'' Qb τb τ'' hP hQ₁ hQ₂ hj hj' hjQ₁ hjQ₂ hmv₁ hmv₂
    hd₁ hd₂ hsim₁ hsim₂ hb₁ hb₂ hsc hdv
  have hnQ₂' : Vp.v (∏ c, τQ₂ c ^ (G.L i').tauData.c.C.α c) = Vp.v (φ ⟨G.πA i, hi (G.πA i).2⟩) := by
    rw [hnQ₂, e₂]
  have hn₁ : Vp.v (∏ c, τ₁ c ^ (G.L i).tauData.c.C.α c) = Vp.v (φ ⟨G.πA i, hi (G.πA i).2⟩) := by
    have u3 := idealNormEqLiftMonomialNorm Vp F₀ N X' V hS (G.L i).tauData.c Q₂ j₁ τ₁ hQ₂ hl
    have u4 := idealNormEqLiftMonomialNorm Vp F₀ N X' V hS (G.L i').tauData.c Q₂ jQ₂ τQ₂ hQ₂ hjQ₂
    rw [← hnQ₂']
    exact NNReal.coe_injective (u3.symm.trans u4)
  refine ⟨Q₂, jQ₁, τQ₁, j₁, τ₁, jQ₂, τQ₂, hQ₂, hjQ₁.2.1, hrQ₁, ?_, hl, hsc', ?_, hn₁, hjQ₂, hrQ₂, hnQ₂'⟩
  · rw [hnQ₁, e₁]
  · rw [hn]; exact hdv'

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChainThroughPoint
