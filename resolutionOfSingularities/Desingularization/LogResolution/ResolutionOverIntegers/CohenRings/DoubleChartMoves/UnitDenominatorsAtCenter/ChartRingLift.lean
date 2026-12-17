import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.CommonPointData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LiftMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartRingLift
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltRing UntiltField UntiltFieldIsValued untiltNorm)
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
  [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}

def toTauSubalgebra (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (a : L.doubleChart.zc.A) : L.tauData.c.A := ⟨a, L.hA.ge a.2⟩

def toZariskiSubalgebra (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (a : L.tauData.c.A) : L.doubleChart.zc.A := ⟨a, L.hA.le a.2⟩

noncomputable def chartRingLift (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (a : L.doubleChart.zc.A) : L.doubleChart.zc.S :=
  L.eS (Ideal.Quotient.mk_surjective (L.tauData.c.fch.ι (toTauSubalgebra L a))).choose

theorem mk_symm_liftElement_eq (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (a : L.doubleChart.zc.A) :
    Ideal.Quotient.mk _ (L.eS.symm (chartRingLift L a)) = L.tauData.c.fch.ι (toTauSubalgebra L a) := by
  rw [chartRingLift, RingEquiv.symm_apply_apply]
  exact (Ideal.Quotient.mk_surjective (L.tauData.c.fch.ι (toTauSubalgebra L a))).choose_spec

theorem ι_eq_mk_liftElement (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (a : L.doubleChart.zc.A) : L.doubleChart.zc.fch.ι a = Ideal.Quotient.mk _ (chartRingLift L a) := by
  have h := L.hσ (toTauSubalgebra L a) a _ rfl (mk_symm_liftElement_eq L a).symm
  rwa [RingEquiv.apply_symm_apply] at h

theorem ofAlgebra_eq_ofChartRing_liftElement (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (a : L.doubleChart.zc.A) :
    ofChartAlgebra p L.doubleChart.zc L.doubleChart.P.J L.doubleChart.P.numUnmatched a = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartRing p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.numUnmatched (chartRingLift L a) := by
  simp only [ofChartAlgebra, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartRing, reductionModPMonomial, RingHom.comp_apply, ι_eq_mk_liftElement, factorToModPMonomial, Ideal.Quotient.factor_mk]

theorem equiv_prod_pow_eq (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) :
    L.eS (∏ i, L.tauData.c.C.coord i ^ L.tauData.c.C.α i) = ∏ i, L.doubleChart.zc.C.coord i ^ L.doubleChart.zc.C.α i := by
  rw [map_prod]
  simp only [map_pow, L.ht, ← L.hα]
  exact Fintype.prod_equiv (finCongr L.hn) _ _ (fun i => by simp [finCongr_apply])

theorem map_symm_mem_span_untiltGenerator (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) {Q : UntiltPoint Vp Λ KV t} {j : L.tauData.c.S →+* WittVector p O} {τ : Fin L.tauData.c.n → O}
    (h : IsChartLift L.tauData.c (AlgHom.id Λ KV) Q j τ) : j (L.eS.symm (L.doubleChart.zc.C.definingEquation p)) ∈ Ideal.span {Q.ξ} := by
  let C : StrictLogChart p L.tauData.c.n L.tauData.c.S := { L.tauData.c.C with g := L.eS.symm L.doubleChart.zc.C.g }
  have hF : C.definingEquation p = L.eS.symm (L.doubleChart.zc.C.definingEquation p) := by
    rw [RingEquiv.eq_symm_apply]
    show L.eS ((p : L.tauData.c.S) - (∏ i, L.tauData.c.C.coord i ^ L.tauData.c.C.α i) * L.eS.symm L.doubleChart.zc.C.g) = _
    rw [map_sub, map_mul, map_natCast, equiv_prod_pow_eq, RingEquiv.apply_symm_apply]; rfl
  have h0 := L.hσ 0 0 (L.tauData.c.C.definingEquation p) rfl (by
    rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl)
  rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h0
  obtain ⟨y, hy⟩ := h0
  have e : j (L.tauData.c.C.definingEquation p) = j (C.definingEquation p) * j (L.eS.symm y) := by
    rw [← map_mul, hF, ← map_mul, mul_comm, hy, RingEquiv.symm_apply_apply]
  have hu : IsUnit (j (L.eS.symm y)) := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isUnitOfDistinguishedDvd Vp _ _ _
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp _ _ C j τ h.2.1) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp _ _ L.tauData.c.C j τ h.2.1) e
  rw [← UntiltChartLift.span_lift_definingEquation_eq_span_untiltGenerator (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) h, e, Ideal.span_singleton_mul_right_unit hu, ← hF]
  exact Ideal.subset_span rfl

theorem exists_mem_support_of_mk_eq (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) {Q : UntiltPoint Vp Λ KV t} {j : L.tauData.c.S →+* WittVector p O} {τ : Fin L.tauData.c.n → O}
    (h : IsChartLift L.tauData.c (AlgHom.id Λ KV) Q j τ) (a : L.doubleChart.zc.A) (s : L.doubleChart.zc.S)
    (hs : L.doubleChart.zc.fch.ι a = Ideal.Quotient.mk _ s) : ∃ hm : (a : KV) ∈ Q.R,
      algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _ (j (L.eS.symm s))) = Q.η ⟨a, hm⟩ := by
  obtain ⟨hm, he⟩ := h.2.2 (toTauSubalgebra L a) _ (mk_symm_liftElement_eq L a)
  refine ⟨hm, (congrArg _ ?_).trans he⟩
  rw [ι_eq_mk_liftElement, Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hs
  obtain ⟨y, hy⟩ := hs
  rw [eq_comm, Ideal.Quotient.eq, ← map_sub, ← map_sub, ← hy, map_mul, map_mul]
  exact Ideal.mul_mem_left _ _ (map_symm_mem_span_untiltGenerator L h)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartRingLift
