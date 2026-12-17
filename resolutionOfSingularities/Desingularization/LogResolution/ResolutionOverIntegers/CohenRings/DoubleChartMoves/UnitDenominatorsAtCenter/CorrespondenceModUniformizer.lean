import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.LinkedChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.OpenBallConstantCoeff
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.UntiltPointOfLift
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ReductionModUniformizer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltField UntiltRing untiltNorm untiltFieldNorm UntiltFieldIsValued UntiltNormIsValuation)
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
section
variable {Vp : PerfectCompleteValuation p O} {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {mt : ℕ} {t : Fin mt → Λ}
theorem v_eq_norm_of_algebraMap_eq (P : UntiltPoint Vp Λ K t) {y : K} (hy : y ∈ P.R) (w : WittVector p O)
    (h : algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ) (Ideal.Quotient.mk _ w) = P.η ⟨y, hy⟩) :
    P.seminorm y = (untiltNorm Vp P.ξ w : ℝ) := by
  unfold UntiltPoint.seminorm
  rw [dif_pos hy, ← h]
  have hC := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp P.ξ P.dist
  rw [hC.2.2.2.2.2.1, hC.1]
theorem mem_span_of_algebraMap_eq_zero (P : UntiltPoint Vp Λ K t) (a : WittVector p O)
    (h : algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ) (Ideal.Quotient.mk _ a) = 0) : a ∈ Ideal.span {P.ξ} := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact (IsFractionRing.injective (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ)) (by rw [h, map_zero])
variable {π : IdealSheaf Λ K} {U : PointSpace Λ K}
theorem exists_quotient_mk_eq_toQuotient (c : ZariskiChart p π U) (a : c.A) : ∃ s : c.S, Ideal.Quotient.mk _ s = c.fch.ι a :=
  Ideal.Quotient.mk_surjective _
theorem exists_sub_monomial_mul_eq_toQuotient (c : ZariskiChart p π U) (s : c.S) :
    ∃ (a : c.A) (y : c.S), Ideal.Quotient.mk _ (s - c.C.monomial * y) = c.fch.ι a := by
  obtain ⟨a, y, h⟩ := (c.fch.modπ 1).1 s
  exact ⟨a, y, by rw [map_sub, ← pow_one c.C.monomial, ← h, sub_sub_cancel]⟩
theorem reduction_eq_quotient_mk_of_eq (c : ZariskiChart p π U) {a : c.A} {s : c.S} (h : Ideal.Quotient.mk _ s = c.fch.ι a) :
    reductionModPMonomial c a = Ideal.Quotient.mk _ s := by
  rw [reductionModPMonomial, RingHom.comp_apply, ← h]; rfl
theorem constantCoeff_monomial_mul_mem_span {n : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S} {j : S →+* WittVector p O} {τ : Fin n → O}
    (h : IsLift Vp C j τ) (y : S) : WittVector.constantCoeff (j (C.monomial * y)) ∈ Ideal.span {∏ i, τ i ^ C.α i} := by
  obtain ⟨W, hW⟩ := ExistsUntiltPointOfLift.exists_map_monomial_eq_teichmuller_mul_of_isLift Vp C j τ h
  rw [map_mul, hW, map_mul, map_mul, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero, mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
end
section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ}
  {FV : EquivariantBoundaryVariety Λ KV l} {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t} {F₀ : InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}
theorem embedding_coe_mem (CD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek) (a : CD.zc.A) : TD.ι (a : KV) ∈ CD.D.R := by
  rw [CD.P.hR]
  refine Algebra.subset_adjoin (Or.inl ?_)
  rw [CD.P.hB₀]
  exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, Set.mem_univ _, rfl⟩)))
theorem exists_correspondModUniformizer (CD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek) (a : CD.zc.A) : ∃ xb : CD.D.Rb, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.CorrespondModUniformizer TD CD.g CD.hb (TD.ι (a : KV)) xb :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartCoordinates.exists_correspondModUniformizer CD.g_ne CD.hR CD.hb_ne CD.hRb ⟨TD.ι a, embedding_coe_mem CD a⟩
theorem coe_uniformizer_eq_prod_coord_pow (CD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek) : ((CD.D.πRb : CD.D.Rb) : TD.Kb) = ∏ i, TD.tiltCoord i ^ TD.α i :=
  (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartCoordinates.tie_of_mem_charts CD.mem).2.2.2.1
def toZariskiSubalgebra (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (a : L.tauData.c.A) : L.doubleChart.zc.A := ⟨a, L.hA ▸ a.2⟩
theorem monomial_image_eq_prod_pow (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) : L.eS L.tauData.c.C.monomial = ∏ i, L.doubleChart.zc.C.coord i ^ L.doubleChart.zc.C.α i := by
  rw [StrictLogChart.monomial, map_prod, ← (finCongr L.hn).prod_comp]
  exact Finset.prod_congr rfl fun i _ => by rw [map_pow, L.ht, ← L.hα]; rfl
theorem reduction_toZariskiChart_eq (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) {a : L.tauData.c.A} {s y : L.tauData.c.S}
    (h : Ideal.Quotient.mk _ (s - L.tauData.c.C.monomial * y) = L.tauData.c.fch.ι a) :
    reductionModPMonomial L.doubleChart.zc (toZariskiSubalgebra L a) = Ideal.Quotient.mk _ (L.eS s) := by
  rw [reduction_eq_quotient_mk_of_eq _ (L.hσ a (toZariskiSubalgebra L a) _ rfl h.symm).symm, Ideal.Quotient.eq, map_sub, sub_sub_cancel_left, map_mul, monomial_image_eq_prod_pow]
  exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inr rfl)))
theorem quotient_mk_eq_of_correspond_of_reduction (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) {a : L.doubleChart.zc.A} {s : L.tauData.c.S}
    (h : reductionModPMonomial L.doubleChart.zc a = Ideal.Quotient.mk _ (L.eS s)) {xb : L.doubleChart.D.Rb}
    (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.CorrespondModUniformizer TD L.doubleChart.g L.doubleChart.hb (TD.ι (a : KV)) xb) : Ideal.Quotient.mk _ xb = L.residueMapOnChartRing s := by
  rw [← L.doubleChart.q_S a xb hc, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart.residueMapOnChartRing, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartAlgebra, h]
theorem quotient_mk_eq_of_correspond_of_lift (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) {a : L.tauData.c.A} {s : L.tauData.c.S}
    (h : Ideal.Quotient.mk _ s = L.tauData.c.fch.ι a) {xb : L.doubleChart.D.Rb}
    (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.CorrespondModUniformizer TD L.doubleChart.g L.doubleChart.hb (TD.ι (a : KV)) xb) : Ideal.Quotient.mk _ xb = L.residueMapOnChartRing s :=
  quotient_mk_eq_of_correspond_of_reduction L (a := toZariskiSubalgebra L a) (reduction_toZariskiChart_eq L (y := 0) (by rw [mul_zero, sub_zero, h])) hc
end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ReductionModUniformizer
