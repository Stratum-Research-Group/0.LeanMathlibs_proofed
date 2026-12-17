import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ChartMonomialSections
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

theorem sourceHom_residueFieldToTorsorAlgebraOfChart (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m) (c : kb) :
    Y.sE a (residueFieldToTorsorAlgebraOfChart p ek (Y.L a).doubleChart.kap (Y.L a).doubleChart.P.J (Y.L a).doubleChart.P.numUnmatched c) =
      Ideal.Quotient.mk _ (algebraMap kb (Y.A a) c) := by
  rw [Y.hsE a _ (algebraMap kb _ c) ((Y.L a).doubleChart.q_kb c).symm]
  exact congrArg _ (Subtype.ext (Y.ib.commutes c))

noncomputable def sectionAlgHomModMonomial (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY)
    (a : Fin Y.m) (hr : 0 < r₀) :
    @AlgHom kb (Y.L a).CoordAlgebra (Y.A a ⧸ Ideal.span {(⟨monomial Y, monomial_mem_chartAlgebra Y a⟩ : Y.A a)}) _ _ _
      (residueFieldToTorsorAlgebraOfChart p ek (Y.L a).doubleChart.kap (Y.L a).doubleChart.P.J (Y.L a).doubleChart.P.numUnmatched).toAlgebra _ := by
  letI := (residueFieldToTorsorAlgebraOfChart p ek (Y.L a).doubleChart.kap (Y.L a).doubleChart.P.J (Y.L a).doubleChart.P.numUnmatched).toAlgebra
  exact { toRingHom := (quotientUniformizerToMonomial Y a hr).comp (Y.sE a),
          commutes' := fun c => congrArg (quotientUniformizerToMonomial Y a hr) (sourceHom_residueFieldToTorsorAlgebraOfChart Y a c) }

theorem exists_quotientUniformizerToMonomial_sourceHom_tiltCoord (hek : TiltChartCoordinatesCompatible Vp Λ kb) (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m) (hr : 0 < r₀) (k : Fin TD.r) :
    ∃ x : Y.A a, (x : KY) = Y.ib (TD.tiltCoord k) ∧
      quotientUniformizerToMonomial Y a hr (Y.sE a (TiltChartMixedData.coordinateRingToChartRing (Y.L a).doubleChart (Y.hM a) (MvPolynomial.X (Sum.inl k)))) = Ideal.Quotient.mk _ x := by
  have hc := hek red t FV TD ek (Y.L a).doubleChart
  refine ⟨⟨Y.ib ((Y.L a).doubleChart.xbD ((Y.L a).doubleChart.P.σ.symm (Sum.inl k)) : TD.Kb), Y.hRb a _⟩, ?_, ?_⟩
  · change Y.ib ((Y.L a).doubleChart.tiltCoord k) = _
    rw [hc.1 k]
  · rw [TiltChartMixedData.productChartMap_X_inl, Y.hsE a _ _ (hc.2.1 k).symm]; rfl

theorem exists_quotientUniformizerToMonomial_sourceHom_radiusCoord (hek : TiltChartCoordinatesCompatible Vp Λ kb) (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m) (hr : 0 < r₀) (m : Fin Y.M) :
    ∃ x : Y.A a, (x : KY) = Y.ib ((Y.L a).doubleChart.radiusCoord (Fin.cast (Y.hM a).symm m)) ∧
      quotientUniformizerToMonomial Y a hr (Y.sE a (TiltChartMixedData.coordinateRingToChartRing (Y.L a).doubleChart (Y.hM a) (MvPolynomial.X (Sum.inr m)))) = Ideal.Quotient.mk _ x := by
  have hc := hek red t FV TD ek (Y.L a).doubleChart
  refine ⟨⟨Y.ib ((Y.L a).doubleChart.xbD ((Y.L a).doubleChart.radiusCoordIndex (Fin.cast (Y.hM a).symm m)) : TD.Kb), Y.hRb a _⟩, rfl, ?_⟩
  rw [TiltChartMixedData.productChartMap_X_inr, Y.hsE a _ _ (hc.2.2.1 _).symm]; rfl

theorem targetHom_coord_eq_sourceHom (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m) (k : Fin TD.r) :
    Y.tE a (torsorCoord p (Y.L a).doubleChart.zc.C (Y.L a).doubleChart.P.J (Y.L a).doubleChart.P.componentLabel k) =
      Y.sE a (torsorCoord p (Y.L a).doubleChart.zc.C (Y.L a).doubleChart.P.J (Y.L a).doubleChart.P.componentLabel k) := by
  calc Y.tE a _ = ((Y.sb a).comp (Y.τ a).tau) _ := (RingHom.congr_fun (Y.sb_t a) _).symm
    _ = Y.sb a ((Y.τ a).baseMap (torsorCoord p (Y.L a).doubleChart.zc.C (Y.L a).doubleChart.P.J (Y.L a).doubleChart.P.componentLabel k)) :=
        congrArg (Y.sb a) (Y.expansion_fixes_monomialCoord a k)
    _ = _ := RingHom.congr_fun (Y.sb_s a) _

theorem exists_sectionMap_tau_reflectedCoord (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m) (hr : 0 < r₀) (m : Fin Y.M) :
    ∃ x : Y.A a, (x : KY) = Y.θB a m ∧
      sectionEvalModMonomial Y a hr ((zeroSectionNbhdMapReindexed Y a).tau (TiltChartMixedData.coordinateRingToChartRing (Y.L a).doubleChart (Y.hM a) (MvPolynomial.X (Sum.inr m)))) =
        Ideal.Quotient.mk _ x := by
  obtain ⟨x, hx, hmk⟩ := Y.hθB a m
  refine ⟨x, hx, ?_⟩
  rw [sectionMap_tau, TiltChartMixedData.productChartMap_X_inr, ← hmk]; rfl

theorem finiteType_residueFieldToTorsorAlgebraOfChart (CD : TiltChart TD ek) : (residueFieldToTorsorAlgebraOfChart p ek CD.kap CD.P.J CD.P.numUnmatched).FiniteType :=
  reducedChartAlgebraCondition (p := p) Λ kb red t ek KV _ _ CD.zc CD.kap CD.P.J CD.P.numUnmatched CD.zc.chart.1

noncomputable def chart (hek : TiltChartCoordinatesCompatible Vp Λ kb) (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY)
    (a : Fin Y.m) (hr : 0 < r₀) (hFT : (residueFieldToTorsorAlgebraOfChart p ek (Y.L a).doubleChart.kap (Y.L a).doubleChart.P.J (Y.L a).doubleChart.P.numUnmatched).FiniteType) :
    TranslatedCoordinateChart (k := kb) (K := KY) TD.r Y.M (Y.e0 + Y.N1) Y.nB (fun k => Y.ib (TD.tiltCoord k)) (monomial Y) where
  A := Y.A a
  T_mem := monomial_mem_chartAlgebra Y a
  θA i := Y.ib ((Y.L a).doubleChart.radiusCoord (Fin.cast (Y.hM a).symm i))
  θB := Y.θB a
  ω := Y.ω a
  bix := Y.bix
  bix_inj := Y.bix_inj
  Esh := (Y.L a).CoordAlgebra
  instCommRingResidueModel := inferInstance
  instAlgebraIntegralCoordinateRingResidueModel := (TiltChartMixedData.coordinateRingToChartRing (Y.L a).doubleChart (Y.hM a)).toAlgebra
  instAlgebraResidueModel := (residueFieldToTorsorAlgebraOfChart p ek (Y.L a).doubleChart.kap (Y.L a).doubleChart.P.J (Y.L a).doubleChart.P.numUnmatched).toAlgebra
  ft := hFT
  unr := TiltChartMixedData.formallyUnramified_productChartMap (Y.L a).doubleChart (Y.hM a)
  s := sectionAlgHomModMonomial Y a hr
  s_X := exists_quotientUniformizerToMonomial_sourceHom_tiltCoord hek Y a hr
  s_θ := exists_quotientUniformizerToMonomial_sourceHom_radiusCoord hek Y a hr
  h := (zeroSectionNbhdMapReindexed Y a).h
  h0 := (zeroSectionNbhdMapReindexed Y a).h0
  tau := (zeroSectionNbhdMapReindexed Y a).tau
  tau_k c := (congrArg (awayRingEquivReindexed Y a) (Y.expansion_fixes_residueField a c)).trans (awayRenameEquiv_baseMap (Y.τ a) (baseIndexEquiv Y a) _)
  sb := sectionEvalModMonomial Y a hr
  sb_C e := sectionMap_baseMap Y a hr e
  sb_b c := ⟨Y.bY a ((baseIndexEquiv Y a).symm c), (Y.ωb a c).symm, sectionMap_fiberCoord Y a hr c⟩
  t_θ := exists_sectionMap_tau_reflectedCoord Y a hr

end ChartAtlas

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
