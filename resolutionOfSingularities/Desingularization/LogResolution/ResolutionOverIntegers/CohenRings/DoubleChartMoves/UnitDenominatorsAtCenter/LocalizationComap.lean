import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.TiltChartLocalization
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltField UntiltRing untiltNorm untiltFieldNorm UntiltFieldIsValued UntiltNormIsValuation)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ}
  {FV : EquivariantBoundaryVariety Λ KV l} {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t} {F₀ : InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}

theorem subalgebra_le_comap_localization (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) {q : Ideal TD.AA} (hg : L.doubleChart.g ∉ q) :
    L.tauData.c.A ≤ (localizationAt TD.AA q).comap TD.ι := by
  intro y hy
  rw [Subalgebra.mem_comap]
  exact le_localization_of_denominator_not_mem L.doubleChart hg (embedding_coe_mem L.doubleChart (ReductionModUniformizer.toZariskiSubalgebra L ⟨y, hy⟩))

theorem v_lt_one_iff_not_isUnit_comap (L' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (ψ : TD.AAb →+* O) (φ' : L'.doubleChart.D.Rb →+* O)
    (hψ : ∀ b, ψ b = φ' (inclusionTiltChartAlgebra L'.doubleChart b)) {q : Ideal TD.AA} (hqp : q.IsPrime)
    (hq : ∀ (a : TD.AA) (b : TD.AAb),
      TD.residueEquiv (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b → (a ∈ q ↔ Vp.v (ψ b) < 1))
    (hg : L'.doubleChart.g ∉ q) (hπ : Vp.v (φ' L'.doubleChart.D.πRb) < 1) (P : UntiltPoint Vp Λ KV t)
    (j' : L'.tauData.c.S →+* WittVector p O) (τ' : Fin L'.tauData.c.n → O)
    (hl : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift L'.tauData.c (AlgHom.id Λ KV) P j' τ') (hU : L'.LiesUnder φ' j' τ') (y : L'.tauData.c.A) :
    P.seminorm (y : KV) < 1 ↔
      ¬ IsUnitIn ((localizationAt TD.AA q).comap TD.ι) (y : KV) := by
  obtain ⟨s, hs⟩ := ReductionModUniformizer.exists_quotient_mk_eq_toQuotient L'.tauData.c y
  obtain ⟨xb, hc⟩ := ReductionModUniformizer.exists_correspondModUniformizer L'.doubleChart (ReductionModUniformizer.toZariskiSubalgebra L' y)
  have hqS : Ideal.Quotient.mk _ xb = L'.residueMapOnChartRing s := ReductionModUniformizer.quotient_mk_eq_of_correspond_of_lift L' hs hc
  change Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.CorrespondModUniformizer TD _ _ (TD.ι (y : KV)) _ at hc
  obtain ⟨m, a, b, ha, hb', hab⟩ := hc
  have hgm : L'.doubleChart.g ^ m ∉ q := fun h => hg (hqp.mem_of_pow_mem m h)
  have hdiv : TD.ι (y : KV) = (a : TD.Kh) / ((L'.doubleChart.g ^ m : TD.AA) : TD.Kh) := by
    rw [← ha]; push_cast
    rw [mul_div_cancel_right₀ _ (pow_ne_zero _ L'.doubleChart.g_ne)]
  have s1 : ¬ IsUnitIn ((localizationAt TD.AA q).comap TD.ι) (y : KV) ↔ a ∈ q := by
    rw [isUnit_comap_iff, hdiv, isUnit_div_localization_iff hqp a _ hgm, not_not]
  have hbx : inclusionTiltChartAlgebra L'.doubleChart b = xb * inclusionTiltChartAlgebra L'.doubleChart L'.doubleChart.hb ^ m := Subtype.ext (by
    rw [coe_inclusion_apply, ← hb']; push_cast; rfl)
  have s3 : Vp.v (ψ b) = Vp.v (φ' xb) := by
    rw [hψ, hbx, map_mul, map_pow, map_mul, map_pow, v_eq_one_of_isUnit Vp ((isUnit_tiltDenominator L'.doubleChart).map φ'), one_pow, mul_one]
  have s4 : Vp.v (φ' xb) < 1 ↔ Vp.v (WittVector.constantCoeff (j' s)) < 1 :=
    v_lt_one_iff_of_v_sub_lt_one Vp (lt_of_le_of_lt (v_le_of_mem_span_singleton Vp (hU.2 s xb hqS)) hπ)
  obtain ⟨hy, hη⟩ := hl.2.2 y s hs
  have s5 := ReductionModUniformizer.v_eq_norm_of_algebraMap_eq P hy (j' s) hη
  rw [AlgHom.id_apply] at s5
  rw [s1, hq a b hab, s3, s4, s5, NNReal.coe_lt_one, OpenUnitBallPoint.untiltNorm_lt_one_iff Vp P.dist]
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination
