import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.SeminormOfMonomial
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.BoundaryMonomialReading

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltField UntiltRing untiltNorm untiltFieldNorm UntiltFieldIsValued UntiltNormIsValuation)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ}
  {FV : EquivariantBoundaryVariety Λ KV l} {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t} {F₀ : InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}

theorem v_tiltUniformizer_eq_v_prod_pow (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) {φ : L.doubleChart.D.Rb →+* O} {τ : L.doubleChart.D.S →+* O} {Ph : UntiltPoint Vp Λ TD.Kh t}
    {j : L.doubleChart.D.S →+* WittVector p O} {P : UntiltPoint Vp Λ KV t} (hτ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint.AgreesModP L.doubleChart.D φ τ) (hD : L.doubleChart.D.IsChartLift Vp Ph j)
    (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds Vp L.doubleChart.D.C j τ) (hRestrictionInTube : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint.IsRestriction TD.ι Ph P) (hzc : ∀ a ∈ L.doubleChart.zc.A, a ∈ P.R)
    {jV : L.tauData.c.S →+* WittVector p O} {τV : Fin L.tauData.c.n → O} (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift L.tauData.c (AlgHom.id Λ KV) P jV τV) :
    Vp.v (φ L.doubleChart.D.πRb) = Vp.v (∏ i, τV i ^ L.tauData.c.C.α i) := by
  have hCy := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  have hπv := seminorm_prod_coord_pow_eq_v_tiltUniformizer L.doubleChart hτ hD hC
  have h2 := (RestrictionInTube.seminorm_le_one_and_monomial_eq hCy L.doubleChart hD hRestrictionInTube hzc).2
  obtain ⟨h, e⟩ := ReductionModUniformizer.exists_mem_algebraMap_eq_of_isChartLift L hL _ L.tauData.c.C.monomial (by rw [ReductionModUniformizer.monomial_image_eq_prod_pow]; exact ReductionModUniformizer.quotient_mk_prod_pow_eq_toQuotient _)
  have hPv := ReductionModUniformizer.v_eq_norm_of_algebraMap_eq P h _ e
  rw [StrictLogChart.monomial, ReductionModUniformizer.norm_prod_pow_eq_v P.dist _ hL.2.1] at hPv
  have hfin : (Vp.v (φ L.doubleChart.D.πRb) : ℝ) = (Vp.v (∏ i, τV i ^ L.tauData.c.C.α i) : ℝ) := by
    rw [← hπv, ← h2, hPv]
  exact_mod_cast hfin

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.BoundaryMonomialReading
