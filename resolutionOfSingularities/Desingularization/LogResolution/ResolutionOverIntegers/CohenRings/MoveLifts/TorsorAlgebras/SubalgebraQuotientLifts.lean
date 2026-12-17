import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.MonomialChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.FormallyUnramifiedPowerSeriesLifts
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

theorem coe_uniformizer (a : Fin Y.m) : (Y.πA a : KY) = monomial Y ^ r₀ := by
  rw [uniformizer_eq_chartMonomial_pow, SubmonoidClass.coe_pow, coe_chartMonomial]

def MapsCoordsToValues (a : Fin Y.m) (w : (Y.L a).CoordAlgebra →+* Y.A a ⧸ Ideal.span {Y.πA a}) (θ : Fin Y.M → KY) : Prop :=
  ∀ q, ∃ x : Y.A a, (x : KY) = Sum.elim (fun k => Y.ib (TD.tiltCoord k)) θ q ∧
    w (TiltChartMixedData.coordinateRingToChartRing (Y.L a).doubleChart (Y.hM a) (MvPolynomial.X q)) = Ideal.Quotient.mk _ x

theorem valuesAt_sourceHom (hek : TiltChartCoordinatesCompatible Vp Λ kb) (a : Fin Y.m) :
    MapsCoordsToValues Y a (Y.sE a) (fun m => Y.ib ((Y.L a).doubleChart.radiusCoord (Fin.cast (Y.hM a).symm m))) := by
  have hc := hek red t FV TD ek (Y.L a).doubleChart
  rintro (k | m)
  · refine ⟨⟨Y.ib ((Y.L a).doubleChart.xbD ((Y.L a).doubleChart.P.σ.symm (Sum.inl k)) : TD.Kb), Y.hRb a _⟩, ?_, ?_⟩
    · change Y.ib ((Y.L a).doubleChart.tiltCoord k) = Y.ib (TD.tiltCoord k)
      rw [hc.1 k]
    · rw [TiltChartMixedData.productChartMap_X_inl]; exact Y.hsE a _ _ (hc.2.1 k).symm
  · refine ⟨⟨Y.ib ((Y.L a).doubleChart.xbD ((Y.L a).doubleChart.radiusCoordIndex (Fin.cast (Y.hM a).symm m)) : TD.Kb), Y.hRb a _⟩, rfl, ?_⟩
    rw [TiltChartMixedData.productChartMap_X_inr]; exact Y.hsE a _ _ (hc.2.2.1 _).symm

theorem valuesAt_targetHom (hek : TiltChartCoordinatesCompatible Vp Λ kb) (a : Fin Y.m) : MapsCoordsToValues Y a (Y.tE a) (Y.θB a) := by
  rintro (k | m)
  · obtain ⟨x, hx, h⟩ := valuesAt_sourceHom Y hek a (Sum.inl k)
    refine ⟨x, hx, ?_⟩
    rw [TiltChartMixedData.productChartMap_X_inl] at h ⊢
    exact (targetHom_coord_eq_sourceHom Y a k).trans h
  · obtain ⟨x, hx, h⟩ := Y.hθB a m
    exact ⟨x, hx, by rw [TiltChartMixedData.productChartMap_X_inr]; exact h.symm⟩

theorem inclusion_uniformizer (a b : Fin Y.m) (R : Subalgebra kb KY) (ha : Y.A a ≤ R) (hb : Y.A b ≤ R) :
    Subalgebra.inclusion ha (Y.πA a) = (⟨Y.πA b, hb (Y.πA b).2⟩ : R) :=
  Subtype.ext (by rw [Subalgebra.coe_inclusion, coe_uniformizer, coe_uniformizer])

noncomputable def liftToSubalgebraQuotient (a b : Fin Y.m) (R : Subalgebra kb KY) (ha : Y.A a ≤ R) (hb : Y.A b ≤ R)
    (w : (Y.L a).CoordAlgebra →+* Y.A a ⧸ Ideal.span {Y.πA a}) :
    (Y.L a).CoordAlgebra →+* R ⧸ Ideal.span {(⟨Y.πA b, hb (Y.πA b).2⟩ : R)} :=
  (Ideal.quotientMap _ (Subalgebra.inclusion ha).toRingHom (by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    refine Ideal.mem_comap.2 ?_
    rw [show (Subalgebra.inclusion ha).toRingHom (Y.πA a) = ⟨Y.πA b, hb (Y.πA b).2⟩ from inclusion_uniformizer Y a b R ha hb]
    exact Ideal.mem_span_singleton_self _)).comp w

theorem liftsTo_liftTo (a b : Fin Y.m) (R : Subalgebra kb KY) (ha : Y.A a ≤ R) (hb : Y.A b ≤ R)
    (w : (Y.L a).CoordAlgebra →+* Y.A a ⧸ Ideal.span {Y.πA a}) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LiftsAlong ha (Y.πA a) w ⟨Y.πA b, hb (Y.πA b).2⟩ (liftToSubalgebraQuotient Y a b R ha hb w) := by
  intro e c h
  rw [liftToSubalgebraQuotient, RingHom.comp_apply, ← h]
  rfl

theorem mk_uniformizer_eq_monomial_pow (b : Fin Y.m) (R : Subalgebra kb KY) (hb : Y.A b ≤ R) (hT : monomial Y ∈ R) :
    (⟨Y.πA b, hb (Y.πA b).2⟩ : R) = ⟨monomial Y, hT⟩ ^ r₀ :=
  Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact coe_uniformizer Y b)

noncomputable def subalgebraQuotientUniformizerToMonomial (b : Fin Y.m) (R : Subalgebra kb KY) (hb : Y.A b ≤ R) (hT : monomial Y ∈ R) :
    R ⧸ Ideal.span {(⟨Y.πA b, hb (Y.πA b).2⟩ : R)} →+* R ⧸ Ideal.span {(⟨monomial Y, hT⟩ : R)} :=
  Ideal.Quotient.factor (by
    rw [Ideal.span_le, Set.singleton_subset_iff, mk_uniformizer_eq_monomial_pow Y b R hb hT]
    exact Ideal.mem_span_singleton.2 (dvd_pow_self _ hr.ne'))

theorem quotientMonomialMap_liftTo_of_eq_mk (a b : Fin Y.m) (R : Subalgebra kb KY) (ha : Y.A a ≤ R) (hb : Y.A b ≤ R) (hT : monomial Y ∈ R)
    (w : (Y.L a).CoordAlgebra →+* Y.A a ⧸ Ideal.span {Y.πA a}) (e : (Y.L a).CoordAlgebra) (x : Y.A a)
    (h : w e = Ideal.Quotient.mk _ x) :
    subalgebraQuotientUniformizerToMonomial Y hr b R hb hT (liftToSubalgebraQuotient Y a b R ha hb w e) = Ideal.Quotient.mk _ ⟨x, ha x.2⟩ := by
  rw [liftToSubalgebraQuotient, RingHom.comp_apply, h]
  rfl

include hr in
theorem not_isUnit_uniformizer_of_not_isUnit_monomial (b : Fin Y.m) (R : Subalgebra kb KY) (hb : Y.A b ≤ R) (hT : monomial Y ∈ R)
    (hu : ¬ IsUnit (⟨monomial Y, hT⟩ : R)) : ¬ IsUnit (⟨Y.πA b, hb (Y.πA b).2⟩ : R) := by
  rw [mk_uniformizer_eq_monomial_pow Y b R hb hT, isUnit_pow_iff hr.ne']
  exact hu

theorem formallyUnramified_comp_coordinateRingToChartRing (CD : TiltChart TD ek) {n0 : ℕ} (hn : CD.zc.n = n0) {L : Type u} [CommRing L]
    (f : TorsorAlgebra p CD.zc.C CD.P.J CD.P.numUnmatched →+* L) (hf : (f.comp (polynomialToTorsorAlgebra p kb CD.zc.C CD.P.J CD.P.componentLabel)).FormallyUnramified) :
    (f.comp (TiltChartMixedData.coordinateRingToChartRing CD hn)).FormallyUnramified := by
  have h2 : (MvPolynomial.rename (R := ULift.{u} ℤ) (Sum.map (id : Fin TD.r → Fin TD.r) (Fin.cast hn.symm))).toRingHom.FormallyUnramified :=
    RingHom.FormallyUnramified.of_surjective (by
      intro x
      refine ⟨MvPolynomial.rename (Sum.map id (Fin.cast hn)) x, ?_⟩
      change (MvPolynomial.rename _) ((MvPolynomial.rename _) x) = x
      rw [MvPolynomial.rename_rename]
      convert MvPolynomial.rename_id_apply x
      ext q; cases q <;> rfl)
  have := RingHom.FormallyUnramified.comp h2 hf
  rwa [RingHom.comp_assoc] at this

end ChartAtlas

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
