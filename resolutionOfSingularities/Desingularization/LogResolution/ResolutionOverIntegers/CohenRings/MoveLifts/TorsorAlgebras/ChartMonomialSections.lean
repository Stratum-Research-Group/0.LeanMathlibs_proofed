import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.LinkedChartProductData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ProductChartMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.AwayRenameEquiv
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace ChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
  [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV} {r₀ : ℕ} {KY : Type u} [Field KY] [Algebra kb KY]

noncomputable def monomial (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) : KY := Y.ib (∏ k, TD.tiltCoord k ^ Y.γ k)

noncomputable def chartMonomial (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m) : Y.A a := ∏ k, Y.XA a k ^ Y.γ k

theorem coe_chartMonomial (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m) : (chartMonomial Y a : KY) = monomial Y := by
  rw [chartMonomial, monomial, map_prod]
  push_cast
  simp only [map_pow, Y.hXA]

theorem monomial_mem_chartAlgebra (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m) : monomial Y ∈ Y.A a := by
  rw [← coe_chartMonomial]; exact (chartMonomial Y a).2

theorem mk_monomial_eq_chartMonomial (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m) : (⟨monomial Y, monomial_mem_chartAlgebra Y a⟩ : Y.A a) = chartMonomial Y a :=
  Subtype.ext (coe_chartMonomial Y a).symm

theorem uniformizer_eq_chartMonomial_pow (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m) : Y.πA a = chartMonomial Y a ^ r₀ := by
  rw [(Y.hπA a).2, chartMonomial, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Y.hγ k, ← pow_mul, mul_comm]

theorem span_uniformizer_le_span_monomial (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m) (hr : 0 < r₀) :
    Ideal.span {Y.πA a} ≤ Ideal.span {(⟨monomial Y, monomial_mem_chartAlgebra Y a⟩ : Y.A a)} := by
  rw [Ideal.span_le, Set.singleton_subset_iff, mk_monomial_eq_chartMonomial, uniformizer_eq_chartMonomial_pow]
  exact Ideal.mem_span_singleton.2 (dvd_pow_self _ hr.ne')

noncomputable def quotientUniformizerToMonomial (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m) (hr : 0 < r₀) :
    Y.A a ⧸ Ideal.span {Y.πA a} →+* Y.A a ⧸ Ideal.span {(⟨monomial Y, monomial_mem_chartAlgebra Y a⟩ : Y.A a)} :=
  Ideal.Quotient.factor (span_uniformizer_le_span_monomial Y a hr)

theorem quotientUniformizerToMonomial_mk (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m) (hr : 0 < r₀) (x : Y.A a) :
    quotientUniformizerToMonomial Y a hr (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x := rfl

def baseIndexEquiv (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m) : Fin (Y.L a).tauData.cB.n ≃ Fin Y.nB := finCongr (Y.hnB a)

noncomputable def zeroSectionNbhdMapReindexed (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m) : ZeroSectionNbhdMap (Y.L a).CoordAlgebra Y.nB := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ZeroSectionNeighborhood.renameZeroSectionNbhdMap (Y.τ a) (baseIndexEquiv Y a)

noncomputable def awayRingEquivReindexed (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m) :
    Localization.Away (Y.τ a).h ≃+* Localization.Away (zeroSectionNbhdMapReindexed Y a).h :=
  Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ZeroSectionNeighborhood.awayRenameEquiv (baseIndexEquiv Y a) (Y.τ a).h

theorem chartAwayEquiv_tau (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m) (e : (Y.L a).CoordAlgebra) :
    (zeroSectionNbhdMapReindexed Y a).tau e = awayRingEquivReindexed Y a ((Y.τ a).tau e) := rfl

theorem chartAwayEquiv_symm_baseMap (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m) (e : (Y.L a).CoordAlgebra) :
    (awayRingEquivReindexed Y a).symm ((zeroSectionNbhdMapReindexed Y a).baseMap e) = (Y.τ a).baseMap e :=
  awayRenameEquiv_symm_baseMap (Y.τ a) (baseIndexEquiv Y a) e

theorem chartAwayEquiv_symm_fiberCoord (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m) (c : Fin Y.nB) :
    (awayRingEquivReindexed Y a).symm ((zeroSectionNbhdMapReindexed Y a).fiberCoord c) = (Y.τ a).fiberCoord ((baseIndexEquiv Y a).symm c) :=
  awayRenameEquiv_symm_fiberCoord (Y.τ a) (baseIndexEquiv Y a) c

noncomputable def sectionEvalModMonomial (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m) (hr : 0 < r₀) :
    Localization.Away (zeroSectionNbhdMapReindexed Y a).h →+* Y.A a ⧸ Ideal.span {(⟨monomial Y, monomial_mem_chartAlgebra Y a⟩ : Y.A a)} :=
  (quotientUniformizerToMonomial Y a hr).comp ((Y.sb a).comp (RingEquiv.toRingHom (awayRingEquivReindexed Y a).symm))

theorem sectionMap_apply (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m) (hr : 0 < r₀) (x : Localization.Away (zeroSectionNbhdMapReindexed Y a).h) :
    sectionEvalModMonomial Y a hr x = quotientUniformizerToMonomial Y a hr (Y.sb a ((awayRingEquivReindexed Y a).symm x)) := rfl

theorem sectionMap_baseMap (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m) (hr : 0 < r₀) (e : (Y.L a).CoordAlgebra) :
    sectionEvalModMonomial Y a hr ((zeroSectionNbhdMapReindexed Y a).baseMap e) = quotientUniformizerToMonomial Y a hr (Y.sE a e) := by
  rw [sectionMap_apply, chartAwayEquiv_symm_baseMap, ← Y.sb_s a]; rfl

theorem sectionMap_fiberCoord (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m) (hr : 0 < r₀) (c : Fin Y.nB) :
    sectionEvalModMonomial Y a hr ((zeroSectionNbhdMapReindexed Y a).fiberCoord c) = Ideal.Quotient.mk _ (Y.bY a ((baseIndexEquiv Y a).symm c)) := by
  rw [sectionMap_apply, chartAwayEquiv_symm_fiberCoord, Y.sb_b a]; rfl

theorem sectionMap_tau (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m) (hr : 0 < r₀) (e : (Y.L a).CoordAlgebra) :
    sectionEvalModMonomial Y a hr ((zeroSectionNbhdMapReindexed Y a).tau e) = quotientUniformizerToMonomial Y a hr (Y.tE a e) := by
  have h : (awayRingEquivReindexed Y a).symm ((zeroSectionNbhdMapReindexed Y a).tau e) = (Y.τ a).tau e := (awayRingEquivReindexed Y a).symm_apply_apply ((Y.τ a).tau e)
  rw [sectionMap_apply, h]
  exact congrArg (quotientUniformizerToMonomial Y a hr) (RingHom.congr_fun (Y.sb_t a) e)

end ChartAtlas

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
