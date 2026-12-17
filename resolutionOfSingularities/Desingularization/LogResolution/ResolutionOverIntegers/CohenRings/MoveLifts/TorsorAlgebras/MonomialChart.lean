import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ResidueFieldTorsorChart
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
  (hek : TiltChartCoordinatesCompatible Vp Λ kb) (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m) (hr : 0 < r₀)
  (hFT : (residueFieldToTorsorAlgebraOfChart p ek (Y.L a).doubleChart.kap (Y.L a).doubleChart.P.J (Y.L a).doubleChart.P.numUnmatched).FiniteType)

theorem monomialChart_t_apply (e : (Y.L a).CoordAlgebra) : (chart hek Y a hr hFT).secondSection e = quotientUniformizerToMonomial Y a hr (Y.tE a e) :=
  sectionMap_tau Y a hr e

theorem monomialChart_s_apply (e : (Y.L a).CoordAlgebra) : (chart hek Y a hr hFT).s e = quotientUniformizerToMonomial Y a hr (Y.sE a e) := rfl

theorem monomialChart_isIdentityOnZeroSection : (chart hek Y a hr hFT).TranslationAtZeroEqId := isIdentityOnZeroSection_renameZeroSectionNbhdMap (Y.τ a) (baseIndexEquiv Y a) (Y.t0 a)

theorem monomialChart_isAdditive : (chart hek Y a hr hFT).TranslationAdditive := isAdditiveInFiberCoords_renameZeroSectionNbhdMap (Y.τ a) (baseIndexEquiv Y a) (Y.add a)

theorem monomialChart_fixesCoord : (chart hek Y a hr hFT).FixesMonomialCoords := by
  intro k
  change (zeroSectionNbhdMapReindexed Y a).tau (TiltChartMixedData.coordinateRingToChartRing (Y.L a).doubleChart (Y.hM a) (MvPolynomial.X (Sum.inl k))) =
    (zeroSectionNbhdMapReindexed Y a).baseMap (TiltChartMixedData.coordinateRingToChartRing (Y.L a).doubleChart (Y.hM a) (MvPolynomial.X (Sum.inl k)))
  rw [TiltChartMixedData.productChartMap_X_inl]
  exact (congrArg (awayRingEquivReindexed Y a) (Y.expansion_fixes_monomialCoord a k)).trans (awayRenameEquiv_baseMap (Y.τ a) (baseIndexEquiv Y a) _)

noncomputable def quotientAlgHomUniformizerToMonomial : Y.A a ⧸ Ideal.span {Y.πA a} →ₐ[kb] Y.A a ⧸ Ideal.span {(⟨monomial Y, monomial_mem_chartAlgebra Y a⟩ : Y.A a)} :=
  { quotientUniformizerToMonomial Y a hr with commutes' := fun _ => rfl }

omit [Fact p.Prime] [CharP O p] [PerfectRing O p] in
theorem exists_unit_mul_mem_adjoin_of_quotient_map {A : Subalgebra kb KY} {T π : A}
    (fa : A ⧸ Ideal.span {π} →ₐ[kb] A ⧸ Ideal.span {T})
    (hfa : ∀ x, fa (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x) (S1 : Set (A ⧸ Ideal.span {π}))
    (S2 : Set (A ⧸ Ideal.span {T})) (hS : ∀ y ∈ S1, fa y ∈ Algebra.adjoin kb S2)
    (hlc : ∀ f : A ⧸ Ideal.span {π}, ∃ v w, IsUnit w ∧ f * w = v ∧ v ∈ Algebra.adjoin kb S1 ∧
      w ∈ Algebra.adjoin kb S1) :
    ∀ f : A ⧸ Ideal.span {T}, ∃ v w, IsUnit w ∧ f * w = v ∧ v ∈ Algebra.adjoin kb S2 ∧ w ∈ Algebra.adjoin kb S2 := by
  intro f
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
  obtain ⟨v, w, hw, hfw, hv, hw'⟩ := hlc (Ideal.Quotient.mk _ f)
  have hle : Algebra.adjoin kb S1 ≤ (Algebra.adjoin kb S2).comap fa := Algebra.adjoin_le (fun y hy => hS y hy)
  exact ⟨fa v, fa w, hw.map fa, by rw [← hfa, ← map_mul, hfw], hle hv, hle hw'⟩

theorem monomialChart_residuallyGenerated : (chart hek Y a hr hFT).ResidueGenerated (Set.range (chart hek Y a hr hFT).s) :=
  exists_unit_mul_mem_adjoin_of_quotient_map (quotientAlgHomUniformizerToMonomial Y a hr) (fun _ => rfl) _ _ (by
    rintro y (⟨e, rfl⟩ | ⟨b, x, hx, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl ⟨e, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inr ⟨b, x, hx, rfl⟩)) (Y.lc1 a)

noncomputable def secondSectionEvalModMonomial : Localization.Away (zeroSectionNbhdMapReindexed Y a).h →+* Y.A a ⧸ Ideal.span {(⟨monomial Y, monomial_mem_chartAlgebra Y a⟩ : Y.A a)} :=
  (quotientUniformizerToMonomial Y a hr).comp ((Y.sb' a).comp (RingEquiv.toRingHom (awayRingEquivReindexed Y a).symm))

theorem inverseSectionMap_apply (x : Localization.Away (zeroSectionNbhdMapReindexed Y a).h) :
    secondSectionEvalModMonomial Y a hr x = quotientUniformizerToMonomial Y a hr (Y.sb' a ((awayRingEquivReindexed Y a).symm x)) := rfl

theorem inverseSectionMap_baseMap (e : (Y.L a).CoordAlgebra) : secondSectionEvalModMonomial Y a hr ((zeroSectionNbhdMapReindexed Y a).baseMap e) = sectionEvalModMonomial Y a hr ((zeroSectionNbhdMapReindexed Y a).tau e) :=
  (congrArg (fun z => quotientUniformizerToMonomial Y a hr (Y.sb' a z)) (chartAwayEquiv_symm_baseMap Y a e)).trans
    ((congrArg (quotientUniformizerToMonomial Y a hr) (RingHom.congr_fun (Y.sb'_t a) e)).trans (sectionMap_tau Y a hr e).symm)

theorem inverseSectionMap_fiberCoord (c : Fin Y.nB) : secondSectionEvalModMonomial Y a hr ((zeroSectionNbhdMapReindexed Y a).fiberCoord c) = -sectionEvalModMonomial Y a hr ((zeroSectionNbhdMapReindexed Y a).fiberCoord c) :=
  (congrArg (fun z => quotientUniformizerToMonomial Y a hr (Y.sb' a z)) (chartAwayEquiv_symm_fiberCoord Y a c)).trans
    ((congrArg (quotientUniformizerToMonomial Y a hr) (Y.sb'_b a _)).trans (((quotientUniformizerToMonomial Y a hr).map_neg _).trans
      (congrArg Neg.neg ((quotientUniformizerToMonomial_mk Y a hr _).trans (sectionMap_fiberCoord Y a hr c).symm))))

theorem monomialChart_exists_inverseSection : ∃ sb' : Localization.Away (chart hek Y a hr hFT).h →+*
    (chart hek Y a hr hFT).A ⧸ Ideal.span {(⟨monomial Y, (chart hek Y a hr hFT).T_mem⟩ : (chart hek Y a hr hFT).A)},
    sb'.comp (chart hek Y a hr hFT).baseMap = (chart hek Y a hr hFT).secondSection ∧
    ∀ c, sb' (algebraMap _ _ (MvPolynomial.X c : MvPolynomial (Fin Y.nB) (chart hek Y a hr hFT).Esh)) =
      -(chart hek Y a hr hFT).sb (algebraMap _ _ (MvPolynomial.X c : MvPolynomial (Fin Y.nB) (chart hek Y a hr hFT).Esh)) :=
  ⟨secondSectionEvalModMonomial Y a hr, RingHom.ext (inverseSectionMap_baseMap Y a hr), inverseSectionMap_fiberCoord Y a hr⟩

end ChartAtlas

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
