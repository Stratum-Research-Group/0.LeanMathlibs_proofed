import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.CommonPointData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NearIffReductionEq
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.ChartRingLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.TeichmullerSpanExactness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.DistinguishedConstantCoeff
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.TeichmullerSpanConditions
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

namespace UniformizerSpan

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.UniformizerSpan.mem_span_singleton_of_valuation_eq (Vp : PerfectCompleteValuation p O) {x a b : O} (hx : x ∈ Ideal.span {a}) (h : Vp.v a = Vp.v b) :
    x ∈ Ideal.span {b} := by
  rw [Ideal.mem_span_singleton] at hx ⊢
  exact dvd_trans (Vp.dvd_of_le a b h.le) hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.UniformizerSpan.mul_sub_mul_mem_span_of_mul_eq {Vp : PerfectCompleteValuation p O} (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.MulSubMulMemSpanOfRelation Vp) {k K : Type u} [CommRing k] [Field K] [Algebra k K]
    {mt : ℕ} {t : Fin mt → k} (Q : UntiltPoint Vp k K t) (y₀ y₁ y₂ y₃ : K) (w₀ w₁ w₂ w₃ : WittVector p O)
    (h₀ : ∃ h : y₀ ∈ Q.R, algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _ w₀) = Q.η ⟨y₀, h⟩)
    (h₁ : ∃ h : y₁ ∈ Q.R, algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _ w₁) = Q.η ⟨y₁, h⟩)
    (h₂ : ∃ h : y₂ ∈ Q.R, algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _ w₂) = Q.η ⟨y₂, h⟩)
    (h₃ : ∃ h : y₃ ∈ Q.R, algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _ w₃) = Q.η ⟨y₃, h⟩)
    (hr : y₀ * y₁ = y₂ * y₃) : w₀ * w₁ - w₂ * w₃ ∈ Ideal.span {Q.ξ} := by
  obtain ⟨g₀, e₀⟩ := h₀
  obtain ⟨g₁, e₁⟩ := h₁
  obtain ⟨g₂, e₂⟩ := h₂
  obtain ⟨g₃, e₃⟩ := h₃
  have hy : ∀ i, (![y₀, y₁, y₂, y₃] : Fin 4 → K) i ∈ Q.R := fun i => by
    fin_cases i
    · exact g₀
    · exact g₁
    · exact g₂
    · exact g₃
  exact hE k K t Q ![y₀, y₁, y₂, y₃] hy ![w₀, w₁, w₂, w₃] (fun i => by
    fin_cases i
    · exact e₀
    · exact e₁
    · exact e₂
    · exact e₃) hr

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
  [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV} {KY : Type u} [Field KY] [Algebra kb KY]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.UniformizerSpan.exists_mk_eq_constantCoeff_sub_mem_span (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) {A R : Subalgebra kb KY} (h : A ≤ R) (f : A) (x : Fin TD.r → A)
    (w : L.CoordAlgebra →+* A ⧸ Ideal.span {f}) (g : R) (u : L.CoordAlgebra →+* R ⧸ Ideal.span {g}) (hu : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LiftsAlong h f w g u)
    (φ : R →+* O) (j : L.tauData.c.S →+* WittVector p O)
    (hR : L.IsReductionOf f x w (φ.comp (Subalgebra.inclusion h).toRingHom) j) (s : L.doubleChart.zc.S) :
    ∃ cs : R, u (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartRing p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.numUnmatched s) = Ideal.Quotient.mk _ cs ∧
      φ cs - WittVector.constantCoeff (j (L.eS.symm s)) ∈ Ideal.span {φ ⟨f, h f.2⟩} := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (w (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartRing p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.numUnmatched s))
  refine ⟨⟨a, h a.2⟩, hu _ a ha, ?_⟩
  exact hR.1 (L.eS.symm s) a (by rw [L.eS.apply_symm_apply]; exact ha)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.UniformizerSpan.uniformizer_eq (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartGeometry TD ek F₀ N X' V KY) (a b : Fin G.m) : (G.πA a : KY) = (G.πA b : KY) := by
  have h : ∀ c, (G.πA c : KY) = ∏ k, G.ib (TD.tiltCoord k) ^ TD.α k := fun c => by
    rw [(G.hπA c).2]
    simp [G.hXA]
  rw [h a, h b]
end
end UniformizerSpan

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.UniformizerSpan Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartRingLift in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.chartElementsCongrModUniformizer_of_relation (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.MulSubMulMemSpanOfRelation Vp) (hX : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.ConstantCoeffDistinguishedMemSpan Vp) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.ChartElementsCongrModUniformizer Vp Λ kb := by
  intro red mt t K₀ KV _ _ _ _ _ _ _ _ l FV TD ek F₀ N X' V KY _ _ G _ _ _ _ _ _ _ _ _ _ hAC _ _ hPC i i' D φ hφ0 hφ1
    s₁' d₁' s₂' d₂' hrel c hc
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartRingLift.ofAlgebra_eq_ofChartRing_liftElement, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartRingLift.ofAlgebra_eq_ofChartRing_liftElement, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartRingLift.ofAlgebra_eq_ofChartRing_liftElement, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartRingLift.ofAlgebra_eq_ofChartRing_liftElement] at hc
  have ls₁ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartRingLift.ι_eq_mk_liftElement _ s₁'
  have ld₁ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartRingLift.ι_eq_mk_liftElement _ d₁'
  have ls₂ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartRingLift.ι_eq_mk_liftElement _ s₂'
  have ld₂ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartRingLift.ι_eq_mk_liftElement _ d₂'
  generalize Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartRingLift.chartRingLift _ s₁' = s₁ at hc ls₁
  generalize Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartRingLift.chartRingLift _ d₁' = d₁ at hc ld₁
  generalize Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartRingLift.chartRingLift _ s₂' = s₂ at hc ls₂
  generalize Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartRingLift.chartRingLift _ d₂' = d₂ at hc ld₂
  obtain ⟨Q, jQ, τQ, j₁, τ₁, j₂, τ₂, -, hLQ, hRQ, hπQ, hL1, hConstCoeffClose, hdV, hπ1, hL2, hR2, -⟩ :=
    hPC i i' D.R D.hi D.hi' D.sp D.sp' φ hφ0 hφ1
  have hϖ' : φ ⟨G.πA i', D.hi' (G.πA i').2⟩ = φ ⟨G.πA i, D.hi (G.πA i).2⟩ :=
    congrArg φ (Subtype.ext (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.UniformizerSpan.uniformizer_eq G i' i))
  obtain ⟨a1, hua1, hQa1⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.UniformizerSpan.exists_mk_eq_constantCoeff_sub_mem_span (G.L i) D.hi (G.πA i) (G.XA i) (G.tE i) _ D.u D.hu φ jQ hRQ s₁
  obtain ⟨b1, hub1, hQb1⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.UniformizerSpan.exists_mk_eq_constantCoeff_sub_mem_span (G.L i) D.hi (G.πA i) (G.XA i) (G.tE i) _ D.u D.hu φ jQ hRQ d₁
  obtain ⟨a2, hua2, h2a2⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.UniformizerSpan.exists_mk_eq_constantCoeff_sub_mem_span (G.L i') D.hi' (G.πA i') (G.XA i') (G.tE i') _ D.u' D.hu' φ j₂ hR2 s₂
  obtain ⟨b2, hub2, h2b2⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.UniformizerSpan.exists_mk_eq_constantCoeff_sub_mem_span (G.L i') D.hi' (G.πA i') (G.XA i') (G.tE i') _ D.u' D.hu' φ j₂ hR2 d₂
  rw [hϖ'] at h2a2 h2b2
  rw [hua1, hub2, hua2, hub1, ← map_mul, ← map_mul, ← map_sub, Ideal.Quotient.eq,
    Ideal.mem_span_singleton] at hc
  obtain ⟨z, hz⟩ := hc
  have hc' : φ c - (φ a1 * φ b2 - φ a2 * φ b1) ∈ Ideal.span {φ ⟨G.πA i, D.hi (G.πA i).2⟩} := by
    refine Ideal.mem_span_singleton.2 ⟨φ z, ?_⟩
    have := congrArg φ hz
    simp only [map_sub, map_mul] at this
    exact this
  have hRE := ((nearIffReductionEq Vp _ _ hAC (G.L i).tauData.c.C jQ j₁ τQ τ₁ τQ _ hLQ hL1.2.1 (fun _ _ => rfl)
    (le_of_eq hπQ) hφ1).1 ⟨hConstCoeffClose, hdV⟩).2
  have hx := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.UniformizerSpan.mul_sub_mul_mem_span_of_mul_eq hE Q _ _ _ _ (j₁ ((G.L i).eS.symm s₁)) (j₂ ((G.L i').eS.symm d₂))
    (j₂ ((G.L i').eS.symm s₂)) (j₁ ((G.L i).eS.symm d₁)) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartRingLift.exists_mem_support_of_mk_eq _ hL1 _ _ ls₁)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartRingLift.exists_mem_support_of_mk_eq _ hL2 _ _ ld₂) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartRingLift.exists_mem_support_of_mk_eq _ hL2 _ _ ls₂)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartRingLift.exists_mem_support_of_mk_eq _ hL1 _ _ ld₁) hrel
  have hxi := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.UniformizerSpan.mem_span_singleton_of_valuation_eq Vp (hX Λ KV KV t _ _ (G.L i).tauData.c (AlgHom.id Λ KV) Q j₁ τ₁ hL1 _ hx) hπ1
  rw [← Ideal.Quotient.eq_zero_iff_mem] at hxi ⊢
  rw [← Ideal.Quotient.eq] at hc' hQa1 hQb1 h2a2 h2b2
  have ra := hRE.1 ((G.L i).eS.symm s₁)
  have rb := hRE.1 ((G.L i).eS.symm d₁)
  rw [← Ideal.Quotient.eq] at ra rb
  simp only [map_sub, map_mul] at hxi hc' ra rb ⊢
  rw [hc', hQa1, hQb1, h2a2, h2b2, ← ra, ← rb]
  exact hxi

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.chartElementsCongrModUniformizer (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.ChartElementsCongrModUniformizer Vp Λ kb :=
  chartElementsCongrModUniformizer_of_relation Vp Λ kb (mulSubMulMemSpanOfRelation Vp) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.DistinguishedConstantCoeff.constantCoeffDistinguishedMemSpan Vp)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations
