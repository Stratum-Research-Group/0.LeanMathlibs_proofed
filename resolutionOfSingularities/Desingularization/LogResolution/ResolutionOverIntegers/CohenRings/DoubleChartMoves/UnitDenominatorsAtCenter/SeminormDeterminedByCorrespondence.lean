import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.ValuationOfTiltUniformizer
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.BoundaryMonomialReading

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltField UntiltRing untiltNorm untiltFieldNorm UntiltFieldIsValued UntiltNormIsValuation)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint

theorem seminorm_determined_by_corresponds {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
    (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint.ReadsChartRing Vp Λ kb := by
  intro red mt t K₀ KV _ _ _ _ _ _ _ _ l FV TD ek F₀ N X' V L φ τ Ph j P hpre jV τV hL
  obtain ⟨-, -, -, -, hτ, hD, hC, hRestrictionInTube, -, hzc⟩ := hpre
  have hn := v_tiltUniformizer_eq_v_prod_pow L hτ hD hC hRestrictionInTube hzc hL
  refine ⟨hn, fun s a xb ha hc => ?_⟩
  let a₀ : L.tauData.c.A := ⟨a, L.hA.symm ▸ a.2⟩
  obtain ⟨s₀, hs₀⟩ := ReductionModUniformizer.exists_quotient_mk_eq_toQuotient L.tauData.c a₀
  have h1 := sub_constantCoeff_mem_span_tiltUniformizer L hτ hD hC hRestrictionInTube hL a₀ s₀ hs₀ xb hc
  have h2 :=
    (ReductionModUniformizer.reduction_toZariskiChart_eq L (a := a₀) (y := 0) (by rw [mul_zero, sub_zero, hs₀])).symm.trans ha
  obtain ⟨u, w, huw⟩ := Ideal.mem_span_pair.1 (Ideal.Quotient.eq.1 h2)
  have h3 : s₀ - s = L.eS.symm u * p + L.tauData.c.C.monomial * L.eS.symm w := by
    apply L.eS.injective
    rw [map_sub, ← huw, map_add, map_mul, map_mul, map_natCast, ReductionModUniformizer.monomial_image_eq_prod_pow, L.eS.apply_symm_apply,
      L.eS.apply_symm_apply, mul_comm w]
  have h4 : WittVector.constantCoeff (jV s₀) - WittVector.constantCoeff (jV s) ∈ Ideal.span {φ L.doubleChart.D.πRb} := by
    rw [← map_sub, ← map_sub, h3, map_add, map_add, map_mul jV (L.eS.symm u), map_mul _ (jV _), map_natCast,
      map_natCast, CharP.cast_eq_zero, mul_zero, zero_add]
    exact Ideal.span_singleton_le_span_singleton.mpr (Vp.dvd_of_le _ _ hn.ge) (ReductionModUniformizer.constantCoeff_monomial_mul_mem_span hL.2.1 _)
  have := Ideal.add_mem _ h1 h4
  rwa [sub_add_sub_cancel] at this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.BoundaryMonomialReading
