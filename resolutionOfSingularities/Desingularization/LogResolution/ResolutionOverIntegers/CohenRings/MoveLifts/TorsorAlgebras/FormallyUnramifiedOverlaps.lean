import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.SubalgebraQuotientLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.PowerSeriesLiftReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedPresentationCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedPresentationExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation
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
  (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (hr : 0 < r₀)

include hr in
theorem exists_formallyUnramified_overlap_of_mem_spec_inter (hOA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.ExistsOverlapLocalization.{u} p) (hCM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.CompatibleCompRingHom.{u} p)
    (w : ∀ a, (Y.L a).CoordAlgebra →+* Y.A a ⧸ Ideal.span {Y.πA a}) (hw : Y.toLinkedChartGeometry.CompatibleOnOverlaps w)
    (θ : Fin Y.m → Fin Y.M → KY) (hv : ∀ a, MapsCoordsToValues Y a (w a) (θ a)) (i j : Fin Y.m) (R : Subalgebra kb KY)
    (hR : R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (Y.A i) ∩ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (Y.A j)) (hT : monomial Y ∈ R) :
    ∃ (E' : Type u) (_ : CommRing E') (_ : Algebra (IntegralCoordinateRing kb TD.r Y.M) E')
      (_ : Algebra.FormallyUnramified (IntegralCoordinateRing kb TD.r Y.M) E') (σ : E' →+* R ⧸ Ideal.span {(⟨monomial Y, hT⟩ : R)}),
      (∀ q, ∃ a : R, (a : KY) = Sum.elim (fun k => Y.ib (TD.tiltCoord k)) (θ j) q ∧
        σ (algebraMap (IntegralCoordinateRing kb TD.r Y.M) E' (MvPolynomial.X q)) = Ideal.Quotient.mk _ a) ∧
      ∀ m, ∃ a : R, (a : KY) = θ i m ∧ Ideal.Quotient.mk (Ideal.span {(⟨monomial Y, hT⟩ : R)}) a ∈ Set.range σ := by
  have hi := ExistsInputOfAtlas.le_of_mem_spec hR.1
  have hj := ExistsInputOfAtlas.le_of_mem_spec hR.2
  by_cases hu : IsUnit (⟨monomial Y, hT⟩ : R)
  · refine exists_formallyUnramified_overlap_of_isUnit hT hu _ _ _ (fun q => ?_) (fun m => ?_)
    · obtain ⟨x, hx, -⟩ := hv j q
      have h := hj x.2
      rw [hx] at h
      exact h
    · obtain ⟨x, hx, -⟩ := hv i (Sum.inr m)
      have h := hi x.2
      rw [hx] at h
      exact h
  · have hc := hw i j R hi hj hR.1 hR.2 (not_isUnit_uniformizer_of_not_isUnit_monomial Y hr i R hi hT hu) (liftToSubalgebraQuotient Y i i R hi hi (w i))
      (liftToSubalgebraQuotient Y j i R hj hi (w j)) (liftsTo_liftTo Y i i R hi hi (w i)) (liftsTo_liftTo Y j i R hj hi (w j))
    have hc' := hCM Λ KV (pullback FV.X FV.π) FV.X (Y.L i).doubleChart.zc (Y.L j).doubleChart.zc (Y.L i).doubleChart.P.J (Y.L j).doubleChart.P.J
      TD.r _ _ (Y.L i).doubleChart.P.componentLabel (Y.L j).doubleChart.P.componentLabel _ _ (subalgebraQuotientUniformizerToMonomial Y hr i R hi hT) _ _ hc
    obtain ⟨ovl, ut, h1, h2, -, hunr⟩ := hOA (torsorAlgebraFormallyUnramified (p := p)) Λ KV kb (pullback FV.X FV.π) FV.X
      (Y.L i).doubleChart.zc (Y.L j).doubleChart.zc (Y.L i).doubleChart.P.J (Y.L j).doubleChart.P.J TD.r _ _ (Y.L i).doubleChart.P.componentLabel (Y.L j).doubleChart.P.componentLabel _ _ _
      (by rw [(Y.L j).hJ]) hc'
    refine exists_formallyUnramified_overlap_of_factorization hT _ (θ j) (θ i) (TiltChartMixedData.coordinateRingToChartRing (Y.L j).doubleChart (Y.hM j)) (algebraMap _ _) ovl ut _ _ h1 h2
      (formallyUnramified_comp_coordinateRingToChartRing (Y.L j).doubleChart (Y.hM j) ovl hunr) (fun q => ?_)
      (fun m => TiltChartMixedData.coordinateRingToChartRing (Y.L i).doubleChart (Y.hM i) (MvPolynomial.X (Sum.inr m))) (fun m => ?_)
    · obtain ⟨x, hx, h⟩ := hv j q
      exact ⟨⟨x, hj x.2⟩, hx, quotientMonomialMap_liftTo_of_eq_mk Y hr j i R hj hi hT (w j) _ x h⟩
    · obtain ⟨x, hx, h⟩ := hv i (Sum.inr m)
      exact ⟨⟨x, hi x.2⟩, hx, (quotientMonomialMap_liftTo_of_eq_mk Y hr i i R hi hi hT (w i) _ x h).symm⟩

include hr in
theorem exists_formallyUnramified_powerSeries_lift_of_mem_spec_inter (hek : TiltChartCoordinatesCompatible Vp Λ kb) [Desingularization.LogResolution.FFiniteCharPos kb] (hPowerSeriesLifting : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.PowerSeriesMapExtendsToLocalization.{u}) (hOA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.ExistsOverlapLocalization.{u} p)
    (hCM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.CompatibleCompRingHom.{u} p)
    (hFT : ∀ a, (residueFieldToTorsorAlgebraOfChart p ek (Y.L a).doubleChart.kap (Y.L a).doubleChart.P.J (Y.L a).doubleChart.P.numUnmatched).FiniteType)
    (htE : Y.toLinkedChartGeometry.CompatibleOnOverlaps Y.tE) (i j : Fin Y.m) (R : Subalgebra kb KY)
    (hR : R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (Y.A i) ∩ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (Y.A j)) (hT : monomial Y ∈ R) (P : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation kb KY)
    (hmix : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation (⟨Y.M, Y.e0 + Y.N1, fun k => Y.ib (TD.tiltCoord k), (chart hek Y i hr (hFT i)).θA,
      (chart hek Y i hr (hFT i)).ω⟩ : MixedCoordinates KY TD.r) (monomial Y) P) :
    ∃ (E' : Type u) (_ : CommRing E') (_ : Algebra (IntegralCoordinateRing kb TD.r Y.M) E')
      (_ : Algebra.FormallyUnramified (IntegralCoordinateRing kb TD.r Y.M) E') (tl : E' →+* R ⧸ Ideal.span {(⟨monomial Y, hT⟩ : R)})
      (Ψ : E' →+* MvPowerSeries (Fin P.N) E'),
      (∀ q, ∃ a : R, (a : KY) = Sum.elim (fun k => Y.ib (TD.tiltCoord k)) (Y.θB j) q ∧
        tl (algebraMap (IntegralCoordinateRing kb TD.r Y.M) E' (MvPolynomial.X q)) = Ideal.Quotient.mk _ a) ∧
      (∀ m, ∃ a : R, (a : KY) = Y.θB j m ∧ Ideal.Quotient.mk (Ideal.span {(⟨monomial Y, hT⟩ : R)}) a ∈ Set.range tl) ∧
      ∀ (a : R) (e : E') (ha : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (R : Set KY) (P.τ a)), Ideal.Quotient.mk _ a = tl e →
        reductionModT R ⟨monomial Y, hT⟩ (P.τ a) ha = MvPowerSeries.map tl (Ψ e) := by
  have hi := ExistsInputOfAtlas.le_of_mem_spec hR.1
  have hj := ExistsInputOfAtlas.le_of_mem_spec hR.2
  by_cases hu : IsUnit (⟨monomial Y, hT⟩ : R)
  · refine exists_formallyUnramified_powerSeries_lift_of_isUnit hT hu _ _ (fun q => ?_) P
    obtain ⟨x, hx, -⟩ := valuesAt_targetHom Y hek j q
    have h := hj x.2
    rw [hx] at h
    exact h
  have hEq := mixedPresentationHasCoeffsInChart kb KY (Y.A i) _ (monomial Y) P (Y.chart i) (Y.etA i) (Y.sepA i)
    (monomial_mem_chartAlgebra Y i) hmix
  obtain ⟨Ψ, hcc, hΨA⟩ := exists_powerSeries_lift_reduction_of_additive kb KY (chart hek Y i hr (hFT i)) P (monomialChart_isIdentityOnZeroSection hek Y i hr (hFT i))
    (monomialChart_isAdditive hek Y i hr (hFT i)) hmix hEq.1
  have hpT : P.τ (monomial Y) = MvPowerSeries.C (monomial Y) := by rw [← hmix.1]; exact P.apply_radius
  have hpR := hEq.2 R hR.1
  have hu₁ : (subalgebraQuotientUniformizerToMonomial Y hr i R hi hT).comp (liftToSubalgebraQuotient Y i i R hi hi (Y.tE i)) =
      (ExistsInputOfAtlas.quotientSpanMapOfLE hi (monomial Y) (monomial_mem_chartAlgebra Y i) hT).toRingHom.comp (chart hek Y i hr (hFT i)).secondSection := by
    refine RingHom.ext fun e => ?_
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (Y.tE i e)
    refine (quotientMonomialMap_liftTo_of_eq_mk Y hr i i R hi hi hT (Y.tE i) e c hc.symm).trans ?_
    have h3 : (chart hek Y i hr (hFT i)).secondSection e = quotientUniformizerToMonomial Y i hr (Ideal.Quotient.mk _ c) :=
      (monomialChart_t_apply hek Y i hr (hFT i) e).trans (congrArg (quotientUniformizerToMonomial Y i hr) hc.symm)
    change _ = ExistsInputOfAtlas.quotientSpanMapOfLE hi (monomial Y) (monomial_mem_chartAlgebra Y i) hT ((chart hek Y i hr (hFT i)).secondSection e)
    rw [h3]
    rfl
  have hΨR := expansionModMonomial_eq_map_of_le hi (monomial_mem_chartAlgebra Y i) hT P hpT hEq.1 hpR (chart hek Y i hr (hFT i)).secondSection Ψ hΨA _ hu₁
  have hc := htE i j R hi hj hR.1 hR.2 (not_isUnit_uniformizer_of_not_isUnit_monomial Y hr i R hi hT hu) (liftToSubalgebraQuotient Y i i R hi hi (Y.tE i))
    (liftToSubalgebraQuotient Y j i R hj hi (Y.tE j)) (liftsTo_liftTo Y i i R hi hi (Y.tE i)) (liftsTo_liftTo Y j i R hj hi (Y.tE j))
  have hc' := hCM Λ KV (pullback FV.X FV.π) FV.X (Y.L i).doubleChart.zc (Y.L j).doubleChart.zc (Y.L i).doubleChart.P.J (Y.L j).doubleChart.P.J
    TD.r _ _ (Y.L i).doubleChart.P.componentLabel (Y.L j).doubleChart.P.componentLabel _ _ (subalgebraQuotientUniformizerToMonomial Y hr i R hi hT) _ _ hc
  obtain ⟨ovl, ut, h1, h2, -, hunr⟩ := hOA (torsorAlgebraFormallyUnramified (p := p)) Λ KV kb (pullback FV.X FV.π) FV.X
    (Y.L i).doubleChart.zc (Y.L j).doubleChart.zc (Y.L i).doubleChart.P.J (Y.L j).doubleChart.P.J TD.r _ _ (Y.L i).doubleChart.P.componentLabel (Y.L j).doubleChart.P.componentLabel _ _ _
    (by rw [(Y.L j).hJ]) hc'
  refine exists_formallyUnramified_powerSeries_lift_of_overlap hPowerSeriesLifting hT _ (Y.θB j) P hpT hpR (TiltChartMixedData.coordinateRingToChartRing (Y.L j).doubleChart (Y.hM j)) _ _ ovl ut h1 h2
    (formallyUnramified_comp_coordinateRingToChartRing (Y.L j).doubleChart (Y.hM j) ovl hunr) Ψ hcc hΨR (fun q => ?_)
  obtain ⟨x, hx, h⟩ := valuesAt_targetHom Y hek j q
  exact ⟨⟨x, hj x.2⟩, hx, quotientMonomialMap_liftTo_of_eq_mk Y hr j i R hj hi hT (Y.tE j) _ x h⟩

end ChartAtlas

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
