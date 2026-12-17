import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.UnitDifferenceCondition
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

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltRing UntiltField UntiltFieldIsValued untiltNorm)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.targetCompatibleOfComponentEquations_of_existsMovedLift (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] (hMovedLiftCompat : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.MemSpanProdPowOfPoints Vp) (hCh : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.ExistsMovedLift Vp Λ kb) (hPC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.ExistsCommonTubePointOfMovedLift Vp Λ kb) (hS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.ChartElementsCongrModUniformizer Vp Λ kb) (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.ComponentEquationsCongrModUniformizer Vp Λ kb)
    (hZL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.ComponentEquationsDifferByUnitOfCompatible Vp Λ kb) (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.ExistsUnitTransitions Vp Λ kb) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.TargetCompatibleOfComponentEquations Vp Λ kb := by
  intro hDoubleChartLift hQuotHomogChartIsChart red mt t K₀ KV _ _ _ _ _ _ _ _ l FV TD ek F₀ N X' V KY _ _ G h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    hLab hU hGL i i' R hi hi' sp sp' hnu u u' hu hu'
  have hPt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.ExistsCommonTubePointAt G := hPC hQuotHomogChartIsChart red t FV TD ek F₀ N X' V KY G h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hU hGL
    (hCh red t FV TD ek F₀ N X' V KY G h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13)
  let D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.CommonPointData G i i' := ⟨R, hi, hi', sp, sp', u, u', hu, hu'⟩
  have hZD := hZ red t FV TD ek F₀ N X' V KY G h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hPt
    (hZL red t FV TD ek F₀ N X' V KY G h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hLab) i i' D hnu
  have hx : ∀ k, ((G.XA i k : G.A i) : KY) ∈ R := fun k => hi (G.XA i k).2
  let x : Fin TD.r → R := fun k => ⟨_, hx k⟩
  have hxp : ∀ k, Prime (x k) ∨ IsUnit (x k) := by
    intro k
    obtain ⟨h, hh⟩ := G.hprime i R sp k
    have e : x k = ⟨_, h⟩ := Subtype.ext (G.hXA i k)
    rw [e]; exact hh
  have hprod : (∏ k, x k ^ TD.α k) = (⟨G.πA i, hi (G.πA i).2⟩ : R) := by
    apply Subtype.ext
    simp only [x, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
    rw [(G.hπA i).2]
    simp only [SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
  have key : ∀ (a b : R ⧸ Ideal.span {(⟨G.πA i, hi (G.πA i).2⟩ : R)}),
      (∀ c : R, Ideal.Quotient.mk _ c = a - b → ∀ φ : R →+* O, φ ⟨G.πA i, hi (G.πA i).2⟩ ≠ 0 →
        Vp.v (φ ⟨G.πA i, hi (G.πA i).2⟩) < 1 → φ c ∈ Ideal.span {φ ⟨G.πA i, hi (G.πA i).2⟩}) → a = b := by
    intro a b h
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (a - b)
    have hm : c ∈ Ideal.span {∏ k, x k ^ TD.α k} := by
      refine hMovedLiftCompat kb KY hDoubleChartLift h12 (G.A i) (G.chart i) R sp x TD.α hxp c ?_
      intro φ h0 h1' _
      rw [hprod] at h0 h1' ⊢
      exact h c hc φ h0 h1'
    rw [hprod, ← Ideal.Quotient.eq_zero_iff_mem, hc] at hm
    exact sub_eq_zero.mp hm
  refine ⟨?_, ?_, hZD.1, hZD.2.1, hZD.2.2.1, hZD.2.2.2⟩
  · intro s₁ d₁ s₂ d₂ hrel
    exact key _ _ (fun c hc φ h0 h1' => hS red t FV TD ek F₀ N X' V KY G h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
      hPt i i' D φ h0 h1' s₁ d₁ s₂ d₂ hrel c hc)
  · intro k s₁ d₁ hrel
    exact key _ _ (fun c hc φ h0 h1' => hL red t FV TD ek F₀ N X' V KY G h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
      hPt i i' D φ h0 h1' k s₁ d₁ hrel c hc)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations
