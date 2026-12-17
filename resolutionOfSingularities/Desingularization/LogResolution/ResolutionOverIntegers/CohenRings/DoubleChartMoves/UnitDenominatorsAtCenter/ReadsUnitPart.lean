import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.UnitPartCongruence
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnitPartReading

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltField UntiltRing untiltNorm untiltFieldNorm UntiltFieldIsValued UntiltNormIsValuation)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint

theorem readsUnitPart {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
    (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint.ReadsUnitPart Vp Λ kb := by
  intro red mt t K₀ KV _ _ _ _ _ _ _ _ l FV TD ek F₀ N X' V L φ τ Ph j P hprem jV τV hjV hteich k hk xb xk hcpt hxk
  obtain ⟨-, -, -, -, hτ, hlift, hcorr, hrestr, -, -⟩ := hprem
  obtain ⟨-, -, -, -, -, hα1, -⟩ := TD.clauses
  obtain ⟨-, ⟨e, hxs, hxX⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartCoordinates.tie_of_mem_charts L.doubleChart.mem
  obtain ⟨hR, -, hdist, hspan, hη⟩ := hlift
  obtain ⟨⟨hϖ0, hϖ1⟩, hcorr1, hcorr2⟩ := hcorr
  obtain ⟨hξeq, hRsub, hηr⟩ := hrestr
  have hxalτ : τ (∏ i, L.doubleChart.D.C.coord i ^ L.doubleChart.D.C.α i) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt L.doubleChart.D.C τ := by
    simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt, map_prod, map_pow]
  have hxal : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt L.doubleChart.D.C τ = φ L.doubleChart.D.πRb := by
    rw [← hxalτ]; exact hτ L.doubleChart.D.πRb _ L.doubleChart.D.hπb.symm
  set ξ' := j (L.doubleChart.D.C.definingEquation p) with hξ'
  set I : Ideal (WittVector p O) :=
    Ideal.span ({WittVector.teichmuller p (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt L.doubleChart.D.C τ), ξ'} : Set _) with hI
  have hTmI : WittVector.teichmuller p (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt L.doubleChart.D.C τ) ∈ I :=
    Ideal.subset_span (Set.mem_insert _ _)
  have hξI : ξ' ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hmonI : j (∏ i, L.doubleChart.D.C.coord i ^ L.doubleChart.D.C.α i) ∈ I := by
    have := hcorr2 (∏ i, L.doubleChart.D.C.coord i ^ L.doubleChart.D.C.α i)
    rw [hxalτ] at this
    simpa using Ideal.add_mem _ this hTmI
  have hpI : ((p : ℕ) : WittVector p O) ∈ I := by
    have h : ((p : ℕ) : WittVector p O) =
        ξ' + j (∏ i, L.doubleChart.D.C.coord i ^ L.doubleChart.D.C.α i) * j L.doubleChart.D.C.g := by
      rw [hξ', StrictLogChart.definingEquation, StrictLogChart.monomial, map_sub, map_natCast, map_mul]; ring
    rw [h]; exact Ideal.add_mem _ hξI (Ideal.mul_mem_right _ _ hmonI)
  have hjI : ∀ s ∈ Ideal.span ({(p : L.doubleChart.D.S), ∏ i, L.doubleChart.D.C.coord i ^ L.doubleChart.D.C.α i} : Set L.doubleChart.D.S),
      j s ∈ I := by
    intro s hs
    have hle : Ideal.span ({(p : L.doubleChart.D.S), ∏ i, L.doubleChart.D.C.coord i ^ L.doubleChart.D.C.α i} : Set L.doubleChart.D.S) ≤
        I.comap j := by
      rw [Ideal.span_le]
      intro y hy
      rcases hy with rfl | rfl
      · show j _ ∈ I; rw [map_natCast]; exact hpI
      · exact hmonI
    exact hle hs
  have hjFF : ∀ s, s ∈ Ideal.span {L.doubleChart.D.C.definingEquation p} → j s ∈ Ideal.span {ξ'} := by
    intro s hs
    exact Ideal.mem_span_singleton.2 (map_dvd j (Ideal.mem_span_singleton.1 hs))
  obtain ⟨-, -, -, hle, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hdist
  have hp : untiltNorm Vp ξ' (p : WittVector p O) ≤ Vp.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt L.doubleChart.D.C τ) := (hle _ _).2 hpI
  set m := (L.doubleChart.P.μ ⟨k, hk⟩).1 with hm
  have hlam := L.doubleChart.P.hlam k hk
  obtain ⟨u, hu⟩ := hlam.1
  set lam' : L.doubleChart.D.R := ((u⁻¹ : (L.doubleChart.D.R)ˣ) : L.doubleChart.D.R) with hlam'
  have hll : L.doubleChart.P.lam k * lam' = 1 := by rw [hlam', ← hu]; exact u.mul_inv
  obtain ⟨sy, hsy⟩ := Ideal.Quotient.mk_surjective (L.doubleChart.D.ι (L.doubleChart.P.lam k))
  obtain ⟨sy', hsy'⟩ := Ideal.Quotient.mk_surjective (L.doubleChart.D.ι lam')
  have hgR : (L.doubleChart.g : TD.Kh) ∈ L.doubleChart.D.R := by
    rw [L.doubleChart.hR]; exact Algebra.subset_adjoin (Or.inl L.doubleChart.g.2)
  have hbR : (L.doubleChart.hb : TD.Kb) ∈ L.doubleChart.D.Rb := by
    rw [L.doubleChart.hRb]; exact Algebra.subset_adjoin (Or.inl L.doubleChart.hb.2)
  have hbR' : (L.doubleChart.hb : TD.Kb)⁻¹ ∈ L.doubleChart.D.Rb := by
    rw [L.doubleChart.hRb]; exact Algebra.subset_adjoin (Or.inr rfl)
  obtain ⟨m', a, b, ha, hb', hK⟩ := hcpt
  have hS : j sy - WittVector.teichmuller p (φ xb) ∈ I :=
    sub_teichmuller_mem_of_correspondModUniformizer L.doubleChart.D (fun (a : TD.AA) (b : TD.AAb) => TD.residueEquiv (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b)
      (ReductionModUniformizer.sub_mem_span_prime_prod_of_reduction_eq L.doubleChart.mem) L.doubleChart.g L.doubleChart.hb ⟨_, hgR⟩ rfl ⟨_, hbR⟩ ⟨_, hbR'⟩ rfl
      (Subtype.ext (mul_inv_cancel₀ L.doubleChart.hb_ne)) L.doubleChart.hκ j τ φ I hjI hcorr2 hτ (L.doubleChart.P.lam k) sy
      hsy.symm xb m' a b ha hb' hK
  have hℓ : j sy * j sy' - 1 ∈ Ideal.span {ξ'} := by
    have h1 : Ideal.Quotient.mk (Ideal.span {L.doubleChart.D.C.definingEquation p}) (sy * sy') = Ideal.Quotient.mk _ 1 := by
      rw [map_mul, hsy, hsy', ← map_mul, hll, map_one, map_one]
    have := hjFF _ (Ideal.Quotient.eq.1 h1)
    rwa [map_sub, map_mul, map_one] at this
  have hek : e k ∈ L.doubleChart.D.C.xs := by rw [hxs]; exact Finset.mem_map_of_mem e (Finset.mem_univ k)
  have hxbk : L.doubleChart.D.XRb (e k) = xk := Subtype.ext ((hxX k).2.1.trans hxk.symm)
  have hτk : τ (L.doubleChart.D.C.coord (e k)) = φ xk := by
    rw [← hxbk]; exact hτ _ _ (L.doubleChart.D.hXb _ hek).symm
  have hc := hcorr1 (e k) hek
  rw [hτk] at hc
  have hck : φ xk ≠ 0 := by
    intro h0
    apply hϖ0
    refine Finset.prod_eq_zero (Finset.mem_univ (e k)) ?_
    rw [hτk, h0, (hxX k).2.2]
    exact zero_pow (Nat.one_le_iff_ne_zero.1 (hα1 k))
  set z : L.doubleChart.D.R := L.doubleChart.D.XR (e k) * lam' with hz
  have hlinv : ((lam' : L.doubleChart.D.R) : TD.Kh) = ((L.doubleChart.P.lam k : L.doubleChart.D.R) : TD.Kh)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← Subalgebra.coe_mul, hll, Subalgebra.coe_one]
  have hzv : (z : TD.Kh) = TD.ι ((L.doubleChart.zc.xA m : L.doubleChart.zc.A) : KV) := by
    rw [hlam.2.1, hz, Subalgebra.coe_mul, (hxX k).1, hlinv, div_eq_mul_inv]
  obtain ⟨sz, hsz⟩ := Ideal.Quotient.mk_surjective (L.doubleChart.D.ι z)
  have hzF : sz - L.doubleChart.D.C.coord (e k) * sy' ∈ Ideal.span {L.doubleChart.D.C.definingEquation p} := by
    refine Ideal.Quotient.eq.1 ?_
    rw [hsz, hz, map_mul, map_mul, L.doubleChart.D.hX _ hek, hsy']
  set i' : Fin L.tauData.c.n := Fin.cast L.hn.symm m with hi'
  obtain ⟨hmemP, hjVs⟩ :=
    ReductionModUniformizer.exists_mem_algebraMap_eq_of_isChartLift L hjV (L.doubleChart.zc.xA m) (L.tauData.c.C.coord i') (by rw [L.ht i', L.doubleChart.zc.hx]; rfl)
  have hιw : TD.ι ((L.doubleChart.zc.xA m : L.doubleChart.zc.A) : KV) = (z : TD.Kh) := hzv.symm
  have hTz : WittVector.teichmuller p (τV i') - j sz ∈ Ideal.span {Ph.ξ} := by
    refine sub_mem_span_of_eq_cast hξeq _ _ (Ph.η ⟨_, hRsub _ hmemP⟩) ?_ ?_
    · rw [← hteich i', hjVs]; exact hηr _ hmemP _
    · exact (congrArg Ph.η (Subtype.ext hιw)).trans (hη z sz hsz)
  rw [← hspan] at hTz
  have hA : WittVector.teichmuller p (τV i') * j sy - j (L.doubleChart.D.C.coord (e k)) ∈ Ideal.span {ξ'} := by
    have h1 := hjFF _ hzF
    rw [map_sub, map_mul] at h1
    have hE : WittVector.teichmuller p (τV i') * j sy - j (L.doubleChart.D.C.coord (e k)) =
        (WittVector.teichmuller p (τV i') - j sz) * j sy +
          (j sz - j (L.doubleChart.D.C.coord (e k)) * j sy') * j sy +
          j (L.doubleChart.D.C.coord (e k)) * (j sy * j sy' - 1) := by ring
    rw [hE]
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ hTz) (Ideal.mul_mem_right _ _ h1))
      (Ideal.mul_mem_left _ _ hℓ)
  obtain ⟨la, hla1, hla2⟩ := unitPart_of_norm_sub_teichmuller_le Vp hdist (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt L.doubleChart.D.C τ) (τV i') (φ xb) (φ xk) (j sy) (j sy')
    (j (L.doubleChart.D.C.coord (e k))) hA hℓ hS hc hck hϖ1 hp
  refine ⟨la, ?_, ?_⟩
  · have ht' : L.eS.symm (L.doubleChart.zc.C.coord m) = L.tauData.c.C.coord i' := by
      rw [RingEquiv.symm_apply_eq, L.ht i']; rfl
    rw [ht', hteich i', Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller]; exact hla1
  · rw [← hxal]; exact hla2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnitPartReading
