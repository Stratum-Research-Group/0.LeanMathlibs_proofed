import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.BoundaryMonomialSpan
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.BoundaryMonomialReading

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltField UntiltRing untiltNorm untiltFieldNorm UntiltFieldIsValued UntiltNormIsValuation)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {jj : ℕ} {FV : EquivariantBoundaryVariety Λ KV jj}
  {TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t jj FV} {ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t}

theorem definingEquation_mem_span_p_prod_coord_pow {n : ℕ} {S : Type u} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) :
    C.definingEquation p ∈ Ideal.span ({(p : S), ∏ i, C.coord i ^ C.α i} : Set S) :=
  Ideal.mem_span_pair.2 ⟨1, -C.g, by simp only [StrictLogChart.definingEquation, StrictLogChart.monomial]; ring⟩

theorem exists_mem_and_sub_mem_span_of_correspondModUniformizer (CD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek) (φ : CD.D.Rb →+* O) (τ : CD.D.S →+* O) (hτ : UnderlyingPoint.AgreesModP CD.D φ τ)
    (y : TD.Kh) (xb : CD.D.Rb) (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.CorrespondModUniformizer TD CD.g CD.hb y xb) :
    ∃ hy : y ∈ CD.D.R, ∀ sx, Ideal.Quotient.mk _ sx = CD.D.ι ⟨y, hy⟩ →
      τ sx - φ xb ∈ Ideal.span {φ CD.D.πRb} := by
  obtain ⟨m, a, b, hya, hxbb, hk⟩ := hc
  have hAR : ∀ z ∈ TD.AA, z ∈ CD.D.R := fun z hz => by
    rw [CD.hR]; exact Algebra.subset_adjoin (Or.inl hz)
  have hAbR : ∀ z ∈ TD.AAb, z ∈ CD.D.Rb := fun z hz => by
    rw [CD.hRb]; exact Algebra.subset_adjoin (Or.inl hz)
  have hgi : (CD.g : TD.Kh)⁻¹ ∈ CD.D.R := by rw [CD.hR]; exact Algebra.subset_adjoin (Or.inr rfl)
  have hhi : (CD.hb : TD.Kb)⁻¹ ∈ CD.D.Rb := by rw [CD.hRb]; exact Algebra.subset_adjoin (Or.inr rfl)
  have hyv : y = (a : TD.Kh) * ((CD.g : TD.Kh)⁻¹) ^ m := by
    rw [← hya, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ CD.g_ne), mul_one]
  have hy : y ∈ CD.D.R := by rw [hyv]; exact mul_mem (hAR _ a.2) (pow_mem hgi m)
  refine ⟨hy, fun sx hsx => ?_⟩
  let xR : CD.D.R := ⟨y, hy⟩
  let gR : CD.D.R := ⟨CD.g, hAR _ CD.g.2⟩
  let aR : CD.D.R := ⟨a, hAR _ a.2⟩
  let hR' : CD.D.Rb := ⟨CD.hb, hAbR _ CD.hb.2⟩
  let bR : CD.D.Rb := ⟨b, hAbR _ b.2⟩
  have e1 : xR * gR ^ m = aR := Subtype.ext (by simp only [xR, gR, aR]; push_cast; exact hya)
  have e2 : xb * hR' ^ m = bR := Subtype.ext (by simp only [hR', bR]; push_cast; exact hxbb)
  obtain ⟨sg, hsg⟩ := Ideal.Quotient.mk_surjective (CD.D.ι gR)
  obtain ⟨sa, hsa⟩ := Ideal.Quotient.mk_surjective (CD.D.ι aR)
  obtain ⟨s'x, hs'x⟩ := Ideal.Quotient.mk_surjective (CD.D.ιb xb)
  obtain ⟨s'h, hs'h⟩ := Ideal.Quotient.mk_surjective (CD.D.ιb hR')
  obtain ⟨s'b, hs'b⟩ := Ideal.Quotient.mk_surjective (CD.D.ιb bR)
  have h1 : sx * sg ^ m - sa ∈ Ideal.span {CD.D.C.definingEquation p} := by
    rw [← Ideal.Quotient.eq, map_mul, map_pow, hsx, hsg, hsa, ← map_pow, ← map_mul, e1]
  have h4 : s'x * s'h ^ m - s'b ∈ Ideal.span {(p : CD.D.S)} := by
    rw [← Ideal.Quotient.eq, map_mul, map_pow, hs'x, hs'h, hs'b, ← map_pow, ← map_mul, e2]
  have h2 := ReductionModUniformizer.sub_mem_span_prime_prod_of_reduction_eq CD.mem a b aR bR sa s'b hk rfl rfl hsa.symm hs'b.symm
  have h3 := ReductionModUniformizer.sub_mem_span_prime_prod_of_reduction_eq CD.mem CD.g CD.hb gR hR' sg s'h CD.hκ rfl rfl hsg.symm hs'h.symm
  have hτh : τ s'h = φ hR' := hτ hR' s'h hs'h
  have hτx : τ s'x = φ xb := hτ xb s'x hs'x
  have hπ : τ (∏ i, CD.D.C.coord i ^ CD.D.C.α i) = φ CD.D.πRb := hτ CD.D.πRb _ CD.D.hπb.symm
  have hu : IsUnit hR' := by
    refine isUnit_iff_exists_inv.2 ⟨⟨(CD.hb : TD.Kb)⁻¹, hhi⟩, Subtype.ext ?_⟩
    simp only [hR', MulMemClass.coe_mul, OneMemClass.coe_one]
    exact mul_inv_cancel₀ CD.hb_ne
  have hu' : IsUnit (τ s'h) := by rw [hτh]; exact hu.map φ
  have key := sub_mem_span_of_congruences τ (CD.D.C.definingEquation p) (∏ i, CD.D.C.coord i ^ CD.D.C.α i) (definingEquation_mem_span_p_prod_coord_pow CD.D.C) m sx sg sa s'x s'h s'b h1 h2 h3 h4 hu'
  rw [hτx, hπ] at key
  exact key
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.BoundaryMonomialReading
