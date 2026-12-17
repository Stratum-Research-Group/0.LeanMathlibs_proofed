import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.DefiningEquationSpan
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

theorem boundaryMonomialAt_eq_map_tiltUniformizer (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) {φ : L.doubleChart.D.Rb →+* O} {τ : L.doubleChart.D.S →+* O} (hτ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint.AgreesModP L.doubleChart.D φ τ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt L.doubleChart.D.C τ = φ L.doubleChart.D.πRb := by
  rw [boundaryMonomialAt_eq_map_prod]
  exact hτ _ _ L.doubleChart.D.hπb.symm

theorem sub_constantCoeff_mem_span_tiltUniformizer (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) {φ : L.doubleChart.D.Rb →+* O} {τ : L.doubleChart.D.S →+* O} {Ph : UntiltPoint Vp Λ TD.Kh t}
    {j : L.doubleChart.D.S →+* WittVector p O} {P : UntiltPoint Vp Λ KV t} (hτ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint.AgreesModP L.doubleChart.D φ τ) (hD : L.doubleChart.D.IsChartLift Vp Ph j)
    (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds Vp L.doubleChart.D.C j τ) (hRestrictionInTube : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint.IsRestriction TD.ι Ph P) {jV : L.tauData.c.S →+* WittVector p O} {τV : Fin L.tauData.c.n → O}
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift L.tauData.c (AlgHom.id Λ KV) P jV τV) (a : L.tauData.c.A) (s : L.tauData.c.S)
    (hs : Ideal.Quotient.mk _ s = L.tauData.c.fch.ι a) (xb : L.doubleChart.D.Rb)
    (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.CorrespondModUniformizer TD L.doubleChart.g L.doubleChart.hb (TD.ι (a : KV)) xb) :
    φ xb - WittVector.constantCoeff (jV s) ∈ Ideal.span {φ L.doubleChart.D.πRb} := by
  obtain ⟨hy, hτp⟩ := exists_mem_and_sub_mem_span_of_correspondModUniformizer L.doubleChart φ τ hτ _ xb hc
  obtain ⟨sx, hsx⟩ := Ideal.Quotient.mk_surjective (L.doubleChart.D.ι ⟨_, hy⟩)
  have h1 := hτp sx hsx
  obtain ⟨hRP, -, hdist, hspan, hη⟩ := hD
  have hηx := hη ⟨_, hy⟩ sx hsx
  obtain ⟨hσP, hση⟩ := hL.2.2 a s hs
  obtain ⟨hξ, hsub, hηr⟩ := hRestrictionInTube
  have hx' := hsub _ hσP
  have e := hηr _ hσP hx'
  have e2 : Ph.η ⟨_, hx'⟩ = Ph.η ⟨_, hRP ⟨_, hy⟩⟩ := rfl
  rw [e2, hηx, ← hση] at e
  have hm := sub_mem_span_of_algebraMap_eq_cast Vp hξ _ _ e
  rw [← hspan] at hm
  have hc2 := hC.2.2 sx
  have hsum : jV s - WittVector.teichmuller p (τ sx) ∈
      Ideal.span ({WittVector.teichmuller p (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt L.doubleChart.D.C τ), j (L.doubleChart.D.C.definingEquation p)} : Set (WittVector p O)) := by
    have e3 : jV s - WittVector.teichmuller p (τ sx) = (jV s - j sx) + (j sx - WittVector.teichmuller p (τ sx)) := by ring
    rw [e3]
    exact Ideal.add_mem _ (Ideal.span_mono (Set.singleton_subset_iff.2 (by simp)) hm) hc2
  have hcc := constantCoeff_mem_span_boundaryMonomialAt Vp _ j τ hdist hC hsum
  rw [map_sub, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller, boundaryMonomialAt_eq_map_tiltUniformizer L hτ] at hcc
  have e4 : φ xb - WittVector.constantCoeff (jV s) = -(τ sx - φ xb) - (WittVector.constantCoeff (jV s) - τ sx) := by ring
  rw [e4]
  exact Ideal.sub_mem _ ((Ideal.neg_mem_iff _).2 h1) hcc

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.BoundaryMonomialReading
