import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.CommonPointData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.MatchedProductCongruence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NearIffReductionEq
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.ChartRingLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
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

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquationCongruence

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltRing UntiltField UntiltFieldIsValued untiltNorm)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartRingLift

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquationCongruence.mk_span_map_eq_of_mk_span_eq {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (π c y : A)
    (h : Ideal.Quotient.mk (Ideal.span {π}) c = Ideal.Quotient.mk _ y) :
    Ideal.Quotient.mk (Ideal.span {φ π}) (φ c) = Ideal.Quotient.mk _ (φ y) := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h ⊢
  simpa [map_sub] using map_dvd φ h

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
  [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV} {KY : Type u} [Field KY] [Algebra kb KY]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquationCongruence.lift_ne_zero_of_mem_logCoords {n : ℕ} {S : Type*} [CommRing S] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j : S →+* WittVector p O} {τ : Fin n → O}
    (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C j τ) {m : Fin n} (hm : m ∈ C.xs) : τ m ≠ 0 := by
  intro h0
  apply h.2.1
  exact Finset.prod_eq_zero (Finset.mem_univ m) (by rw [h0]; exact zero_pow (by have := C.α_pos m hm; omega))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquationCongruence.LiftsValueAt (Q : UntiltPoint Vp Λ KV t) (x : KV) (w : WittVector p O) : Prop :=
  ∃ h : x ∈ Q.R, algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _ w) = Q.η ⟨x, h⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquationCongruence.liftsValueAt_chartElement_coordinate (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) {Q : UntiltPoint Vp Λ KV t} {j : L.tauData.c.S →+* WittVector p O}
    {τ : Fin L.tauData.c.n → O} (h : IsChartLift L.tauData.c (AlgHom.id Λ KV) Q j τ) (m : Fin L.doubleChart.zc.n) :
    LiftsValueAt Q (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement L.doubleChart.zc (L.doubleChart.zc.xA m)) (j (L.eS.symm (L.doubleChart.zc.C.coord m))) := exists_mem_support_of_mk_eq L h _ _ (L.doubleChart.zc.hx m)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquationCongruence.liftsValueAt_one (Q : UntiltPoint Vp Λ KV t) : LiftsValueAt Q 1 1 :=
  ⟨Q.R.one_mem, by rw [map_one, map_one]; exact (map_one Q.η).symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquationCongruence.mul_sub_mul_mem_span_of_liftsValueAt (hE : MulSubMulMemSpanOfRelation Vp) (Q : UntiltPoint Vp Λ KV t) {y0 y1 y2 y3 : KV} {w0 w1 w2 w3 : WittVector p O}
    (h0 : LiftsValueAt Q y0 w0) (h1 : LiftsValueAt Q y1 w1) (h2 : LiftsValueAt Q y2 w2) (h3 : LiftsValueAt Q y3 w3) (hr : y0 * y1 = y2 * y3) :
    w0 * w1 - w2 * w3 ∈ Ideal.span {Q.ξ} := by
  have hy : ∀ i, (![y0, y1, y2, y3] : Fin 4 → KV) i ∈ Q.R := by
    intro i; fin_cases i
    exacts [h0.1, h1.1, h2.1, h3.1]
  exact hE Λ KV t Q ![y0, y1, y2, y3] hy ![w0, w1, w2, w3]
    (by intro i; fin_cases i; exacts [h0.2, h1.2, h2.2, h3.2]) hr

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquationCongruence.componentLabel_eq_inl_of_mem (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (k : Fin TD.r) (hk : k ∈ L.doubleChart.P.I) :
    L.doubleChart.P.componentLabel k = Sum.inl (L.doubleChart.P.μ ⟨k, hk⟩) := by
  simp [ProductDoubleChartOverData.componentLabel, Equiv.sumCompl_symm_apply_of_pos hk]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquationCongruence.componentLabel_eq_inr_of_not_mem (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (k : Fin TD.r) (hk : k ∉ L.doubleChart.P.I) :
    L.doubleChart.P.componentLabel k = Sum.inr (Fintype.equivFin _ ⟨k, hk⟩) := by
  simp [ProductDoubleChartOverData.componentLabel, Equiv.sumCompl_symm_apply_of_neg hk]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquationCongruence.componentEquation_eq_chartElement_of_mem (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (k : Fin TD.r) (hk : k ∈ L.doubleChart.P.I) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.componentEquation L.doubleChart.zc L.doubleChart.P.J L.doubleChart.P.componentLabel k = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement L.doubleChart.zc (L.doubleChart.zc.xA (L.doubleChart.P.μ ⟨k, hk⟩).1) := by
  simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.componentEquation, componentLabel_eq_inl_of_mem L k hk]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquationCongruence.componentEquation_eq_one_of_not_mem (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (k : Fin TD.r) (hk : k ∉ L.doubleChart.P.I) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.componentEquation L.doubleChart.zc L.doubleChart.P.J L.doubleChart.P.componentLabel k = 1 := by
  simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.componentEquation, componentLabel_eq_inr_of_not_mem L k hk]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquationCongruence.exists_logCoord_eq_of_mem_matchedCoords (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (m : Fin L.doubleChart.zc.n) (hm : m ∈ L.doubleChart.P.J) :
    ∃ m' : Fin L.tauData.c.n, m' ∈ L.tauData.c.C.xs ∧ L.eS.symm (L.doubleChart.zc.C.coord m) = L.tauData.c.C.coord m' := by
  refine ⟨Fin.cast L.hn.symm m, (L.hxs _).2 ?_, ?_⟩
  · rw [← L.hJ]; simpa using hm
  · rw [RingEquiv.symm_apply_eq, L.ht]; simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquationCongruence.exists_mk_eq_of_liftsTo (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartGeometry TD ek F₀ N X' V KY) (a : Fin G.m) {R : Subalgebra kb KY} (hA : G.A a ≤ R) {f : R}
    {u : (G.L a).CoordAlgebra →+* R ⧸ Ideal.span {f}} (hu : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LiftsAlong hA (G.πA a) (G.tE a) f u) (e : (G.L a).CoordAlgebra) :
    ∃ x : G.A a, Ideal.Quotient.mk _ x = G.tE a e ∧ u e = Ideal.Quotient.mk _ ⟨x, hA x.2⟩ := by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (G.tE a e)
  exact ⟨x, hx, hu e x hx⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquationCongruence.uniformizer_eq_of_chartAlgebra_le (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartGeometry TD ek F₀ N X' V KY) (i i' : Fin G.m) {R : Subalgebra kb KY} (hi : G.A i ≤ R)
    (hi' : G.A i' ≤ R) : (⟨G.πA i', hi' (G.πA i').2⟩ : R) = ⟨G.πA i, hi (G.πA i).2⟩ := by
  apply Subtype.ext
  show (G.πA i' : KY) = (G.πA i : KY)
  rw [(G.hπA i').2, (G.hπA i).2]
  push_cast
  simp only [G.hXA]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquationCongruence.monomialCoord_eq_of_chartAlgebra_le (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartGeometry TD ek F₀ N X' V KY) (i i' : Fin G.m) {R : Subalgebra kb KY} (hi : G.A i ≤ R)
    (hi' : G.A i' ≤ R) (k : Fin TD.r) : (⟨G.XA i' k, hi' (G.XA i' k).2⟩ : R) = ⟨G.XA i k, hi (G.XA i k).2⟩ := by
  apply Subtype.ext
  show (G.XA i' k : KY) = (G.XA i k : KY)
  rw [G.hXA, G.hXA]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquationCongruence.componentEquationsCongrModUniformizerAt_of_relation (hE : MulSubMulMemSpanOfRelation Vp) (hC : MemSpanOfTeichmullerMulMemSpan Vp) (hX : ConstantCoeffDistinguishedMemSpan Vp) (hAC : MonicPolynomialsHaveRoots Vp)
    (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartGeometry TD ek F₀ N X' V KY) : ComponentEquationsCongrModUniformizerAt G := by
  intro hPC i i' D φ hφ0 hφ1 k s₁' d₁' hrel c hc
  rw [ofAlgebra_eq_ofChartRing_liftElement, ofAlgebra_eq_ofChartRing_liftElement] at hc
  have ls₁ := ι_eq_mk_liftElement _ s₁'
  have ld₁ := ι_eq_mk_liftElement _ d₁'
  generalize chartRingLift _ s₁' = s₁ at hc ls₁
  generalize chartRingLift _ d₁' = d₁ at hc ld₁
  have := noZeroDivisors Vp
  obtain ⟨Q, jQ, τQ, j₁, τ₁, j₂, τ₂, -, hQL, hQR, hQv, h1L, h1C, h1d, h1v, h2L, h2R, -⟩ :=
    hPC i i' D.R D.hi D.hi' D.sp D.sp' φ hφ0 hφ1
  set ϖ := φ ⟨G.πA i, D.hi (G.πA i).2⟩ with hϖ
  have hRE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ReductionEq (G.L i).tauData.c.C jQ j₁ ϖ :=
    ((nearIffReductionEq Vp _ _ hAC (G.L i).tauData.c.C jQ j₁ τQ τ₁ τQ ϖ hQL h1L.2.1 (fun _ _ => rfl) hQv.le hφ1).1
      ⟨h1C, h1d⟩).2
  have hXi : ∀ x ∈ Ideal.span {Q.ξ}, WittVector.constantCoeff x ∈ Ideal.span {ϖ} := fun x hx =>
    Ideal.span_singleton_le_span_singleton.2 (Vp.dvd_of_le _ _ h1v.le)
      (hX Λ KV KV t _ _ (G.L i).tauData.c (AlgHom.id Λ KV) Q j₁ τ₁ h1L x hx)
  obtain ⟨xl', hxl'q, hxl'u⟩ := exists_mk_eq_of_liftsTo G i' D.hi' D.hu' (torsorVar p _ _ _ ((G.L i').doubleChart.P.componentLabel k))
  obtain ⟨xd, hxdq, hxdu⟩ := exists_mk_eq_of_liftsTo G i D.hi D.hu (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartRing p _ _ _ d₁)
  obtain ⟨xl, hxlq, hxlu⟩ := exists_mk_eq_of_liftsTo G i D.hi D.hu (torsorVar p _ _ _ ((G.L i).doubleChart.P.componentLabel k))
  obtain ⟨xs, hxsq, hxsu⟩ := exists_mk_eq_of_liftsTo G i D.hi D.hu (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartRing p _ _ _ s₁)
  have hc2 : Ideal.Quotient.mk (Ideal.span {(⟨G.πA i, D.hi (G.πA i).2⟩ : D.R)}) c =
      Ideal.Quotient.mk _ (⟨xl', D.hi' xl'.2⟩ * ⟨xd, D.hi xd.2⟩ - ⟨xl, D.hi xl.2⟩ * ⟨xs, D.hi xs.2⟩) := by
    rw [hc, hxl'u, hxdu, hxlu, hxsu, map_sub, map_mul, map_mul]
  have hc' : Ideal.Quotient.mk (Ideal.span {ϖ}) (φ c) = Ideal.Quotient.mk _
      (φ ⟨xl', D.hi' xl'.2⟩ * φ ⟨xd, D.hi xd.2⟩ - φ ⟨xl, D.hi xl.2⟩ * φ ⟨xs, D.hi xs.2⟩) := by
    rw [mk_span_map_eq_of_mk_span_eq φ _ c _ hc2, map_sub, map_mul, map_mul]
  rw [← Ideal.Quotient.eq_zero_iff_mem, hc']
  have eD : Ideal.Quotient.mk (Ideal.span {ϖ}) (φ ⟨xd, D.hi xd.2⟩) =
      Ideal.Quotient.mk _ (WittVector.constantCoeff (jQ ((G.L i).eS.symm d₁))) :=
    Ideal.Quotient.eq.2 (hQR.1 _ xd (by rw [RingEquiv.apply_symm_apply]; exact hxdq))
  have eSv : Ideal.Quotient.mk (Ideal.span {ϖ}) (φ ⟨xs, D.hi xs.2⟩) =
      Ideal.Quotient.mk _ (WittVector.constantCoeff (jQ ((G.L i).eS.symm s₁))) :=
    Ideal.Quotient.eq.2 (hQR.1 _ xs (by rw [RingEquiv.apply_symm_apply]; exact hxsq))
  have hD : Ideal.Quotient.mk (Ideal.span {ϖ}) (WittVector.constantCoeff (jQ ((G.L i).eS.symm d₁))) =
      Ideal.Quotient.mk _ (WittVector.constantCoeff (j₁ ((G.L i).eS.symm d₁))) :=
    (Ideal.Quotient.eq.2 (hRE.1 _)).symm
  have hS : Ideal.Quotient.mk (Ideal.span {ϖ}) (WittVector.constantCoeff (jQ ((G.L i).eS.symm s₁))) =
      Ideal.Quotient.mk _ (WittVector.constantCoeff (j₁ ((G.L i).eS.symm s₁))) :=
    (Ideal.Quotient.eq.2 (hRE.1 _)).symm
  have h0 : LiftsValueAt Q (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement _ s₁') _ := exists_mem_support_of_mk_eq (G.L i) h1L _ _ ls₁
  have h3 : LiftsValueAt Q (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement _ d₁') _ := exists_mem_support_of_mk_eq (G.L i) h1L _ _ ld₁
  have hXk : (φ.comp (Subalgebra.inclusion D.hi').toRingHom) (G.XA i' k) = φ ⟨G.XA i k, D.hi (G.XA i k).2⟩ :=
    congrArg φ (monomialCoord_eq_of_chartAlgebra_le G i i' D.hi D.hi' k)
  by_cases hk : k ∈ (G.L i).doubleChart.P.I <;> by_cases hk' : k ∈ (G.L i').doubleChart.P.I
  · obtain ⟨la, hla, hm⟩ := hQR.2.1 k hk xl hxlq
    obtain ⟨la', hla', hm'⟩ := h2R.2.1 k hk' xl' hxl'q
    have e3 : Ideal.Quotient.mk (Ideal.span {ϖ}) (φ ⟨xl, D.hi xl.2⟩) = Ideal.Quotient.mk _ la :=
      Ideal.Quotient.eq.2 hm
    have e1 : Ideal.Quotient.mk (Ideal.span {ϖ}) (φ ⟨xl', D.hi' xl'.2⟩) = Ideal.Quotient.mk _ la' := by
      have h : φ ⟨xl', D.hi' xl'.2⟩ - la' ∈ Ideal.span {φ ⟨G.πA i', D.hi' (G.πA i').2⟩} := hm'
      rw [uniformizer_eq_of_chartAlgebra_le G i i' D.hi D.hi'] at h
      exact Ideal.Quotient.eq.2 h
    obtain ⟨m, hm1, hmt⟩ := exists_logCoord_eq_of_mem_matchedCoords (G.L i) _ ((G.L i).doubleChart.P.μ ⟨k, hk⟩).2
    obtain ⟨m', hm1', hmt'⟩ := exists_logCoord_eq_of_mem_matchedCoords (G.L i') _ ((G.L i').doubleChart.P.μ ⟨k, hk'⟩).2
    obtain ⟨w₁, hw₁, hj₁⟩ := h1L.2.1.1 m hm1
    obtain ⟨w₂, hw₂, hj₂⟩ := h2L.2.1.1 m' hm1'
    have hE4 := mul_sub_mul_mem_span_of_liftsValueAt hE Q h0 (liftsValueAt_chartElement_coordinate (G.L i') h2L ((G.L i').doubleChart.P.μ ⟨k, hk'⟩).1) (liftsValueAt_chartElement_coordinate (G.L i) h1L ((G.L i).doubleChart.P.μ ⟨k, hk⟩).1) h3
      (by rw [componentEquation_eq_chartElement_of_mem (G.L i') k hk', componentEquation_eq_chartElement_of_mem (G.L i) k hk] at hrel; exact hrel)
    rw [hmt, hmt'] at hE4
    obtain ⟨τ, A, B, hτ, hT', hT₁, hAB, hSD⟩ := exists_constantCoeff_mul_sub_mem_span_of_teichmuller Vp hC Q.ξ Q.dist ϖ hXi _ _ _ _ w₁ w₂ (τ₁ m) (τ₂ m')
      (lift_ne_zero_of_mem_logCoords h1L.2.1 hm1) (lift_ne_zero_of_mem_logCoords h2L.2.1 hm1') hw₁ hw₂ hj₁ hj₂ hE4
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 (hRE.2 m hm1)
    rw [hmt] at hla
    rw [hmt', hXk] at hla'
    exact mk_mul_sub_mul_eq_zero_of_mk_eq _ e1 eD e3 eSv (mk_mul_eq_mk_mul_of_both_matched ϖ hτ hT' hT₁ hla hla' hz hAB (Ideal.Quotient.eq.2 hSD) hS hD)
  · obtain ⟨la, hla, hm⟩ := hQR.2.1 k hk xl hxlq
    have e3 : Ideal.Quotient.mk (Ideal.span {ϖ}) (φ ⟨xl, D.hi xl.2⟩) = Ideal.Quotient.mk _ la :=
      Ideal.Quotient.eq.2 hm
    have e1 : Ideal.Quotient.mk (Ideal.span {ϖ}) (φ ⟨xl', D.hi' xl'.2⟩) =
        Ideal.Quotient.mk _ (φ ⟨G.XA i k, D.hi (G.XA i k).2⟩) := by
      have h : φ ⟨xl', D.hi' xl'.2⟩ - φ ⟨G.XA i' k, D.hi' (G.XA i' k).2⟩ ∈
          Ideal.span {φ ⟨G.πA i', D.hi' (G.πA i').2⟩} := h2R.2.2 k hk' xl' hxl'q
      rw [uniformizer_eq_of_chartAlgebra_le G i i' D.hi D.hi', monomialCoord_eq_of_chartAlgebra_le G i i' D.hi D.hi' k] at h
      exact Ideal.Quotient.eq.2 h
    have hE4 := mul_sub_mul_mem_span_of_liftsValueAt hE Q h0 (liftsValueAt_one Q) (liftsValueAt_chartElement_coordinate (G.L i) h1L ((G.L i).doubleChart.P.μ ⟨k, hk⟩).1) h3
      (by rw [componentEquation_eq_one_of_not_mem (G.L i') k hk', componentEquation_eq_chartElement_of_mem (G.L i) k hk] at hrel; exact hrel)
    have hK := hXi _ hE4
    rw [map_sub, map_mul, map_mul, map_one] at hK
    have hT := Ideal.Quotient.eq.2 (hRE.1 ((G.L i).eS.symm ((G.L i).doubleChart.zc.C.coord ((G.L i).doubleChart.P.μ ⟨k, hk⟩).1)))
    exact mk_mul_sub_mul_eq_zero_of_mk_eq _ e1 eD e3 eSv (mk_mul_eq_mk_mul_of_left_matched _ hla hS hD hT (Ideal.Quotient.eq_zero_iff_mem.2 hK))
  · obtain ⟨la', hla', hm'⟩ := h2R.2.1 k hk' xl' hxl'q
    have e3 : Ideal.Quotient.mk (Ideal.span {ϖ}) (φ ⟨xl, D.hi xl.2⟩) =
        Ideal.Quotient.mk _ (φ ⟨G.XA i k, D.hi (G.XA i k).2⟩) :=
      Ideal.Quotient.eq.2 (hQR.2.2 k hk xl hxlq)
    have e1 : Ideal.Quotient.mk (Ideal.span {ϖ}) (φ ⟨xl', D.hi' xl'.2⟩) = Ideal.Quotient.mk _ la' := by
      have h : φ ⟨xl', D.hi' xl'.2⟩ - la' ∈ Ideal.span {φ ⟨G.πA i', D.hi' (G.πA i').2⟩} := hm'
      rw [uniformizer_eq_of_chartAlgebra_le G i i' D.hi D.hi'] at h
      exact Ideal.Quotient.eq.2 h
    have hE4 := mul_sub_mul_mem_span_of_liftsValueAt hE Q h0 (liftsValueAt_chartElement_coordinate (G.L i') h2L ((G.L i').doubleChart.P.μ ⟨k, hk'⟩).1) (liftsValueAt_one Q) h3
      (by rw [componentEquation_eq_chartElement_of_mem (G.L i') k hk', componentEquation_eq_one_of_not_mem (G.L i) k hk] at hrel; exact hrel)
    have hK := hXi _ hE4
    rw [map_sub, map_mul, map_mul, map_one] at hK
    rw [hXk] at hla'
    exact mk_mul_sub_mul_eq_zero_of_mk_eq _ e1 eD e3 eSv (mk_mul_eq_mk_mul_of_right_matched _ hla' hS hD (Ideal.Quotient.eq_zero_iff_mem.2 hK))
  · have e3 : Ideal.Quotient.mk (Ideal.span {ϖ}) (φ ⟨xl, D.hi xl.2⟩) =
        Ideal.Quotient.mk _ (φ ⟨G.XA i k, D.hi (G.XA i k).2⟩) :=
      Ideal.Quotient.eq.2 (hQR.2.2 k hk xl hxlq)
    have e1 : Ideal.Quotient.mk (Ideal.span {ϖ}) (φ ⟨xl', D.hi' xl'.2⟩) =
        Ideal.Quotient.mk _ (φ ⟨G.XA i k, D.hi (G.XA i k).2⟩) := by
      have h : φ ⟨xl', D.hi' xl'.2⟩ - φ ⟨G.XA i' k, D.hi' (G.XA i' k).2⟩ ∈
          Ideal.span {φ ⟨G.πA i', D.hi' (G.πA i').2⟩} := h2R.2.2 k hk' xl' hxl'q
      rw [uniformizer_eq_of_chartAlgebra_le G i i' D.hi D.hi', monomialCoord_eq_of_chartAlgebra_le G i i' D.hi D.hi' k] at h
      exact Ideal.Quotient.eq.2 h
    have hE4 := mul_sub_mul_mem_span_of_liftsValueAt hE Q h0 (liftsValueAt_one Q) (liftsValueAt_one Q) h3
      (by rw [componentEquation_eq_one_of_not_mem (G.L i') k hk', componentEquation_eq_one_of_not_mem (G.L i) k hk] at hrel; exact hrel)
    have hK := hXi _ hE4
    rw [map_sub, map_mul, map_mul, map_one] at hK
    exact mk_mul_sub_mul_eq_zero_of_mk_eq _ e1 eD e3 eSv (mk_mul_eq_mk_mul_of_both_unmatched _ hS hD (Ideal.Quotient.eq_zero_iff_mem.2 hK))

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquationCongruence.componentEquationsCongrModUniformizer_of_relation {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] (hE : MulSubMulMemSpanOfRelation Vp) (hC : MemSpanOfTeichmullerMulMemSpan Vp) (hX : ConstantCoeffDistinguishedMemSpan Vp) : ComponentEquationsCongrModUniformizer Vp Λ kb := by
  intro red mt t K₀ KV _ _ _ _ _ _ _ _ l FV TD ek F₀ N X' V KY _ _ G _ _ _ _ _ _ _ _ _ _ hAC _ _
  exact componentEquationsCongrModUniformizerAt_of_relation hE hC hX hAC G

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquationCongruence
