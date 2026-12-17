import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.ChartLiftOfCorrespondence
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CorrespondingLift

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltField UntiltRing untiltNorm untiltFieldNorm UntiltFieldIsValued UntiltNormIsValuation)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}

theorem corresponds_of_isChartLift (TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t l FV) (D D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ TD.Kh kb TD.Kb)
    (hD : D ∈ TD.T.ch) (hD' : D' ∈ TD.T.ch) {g : TD.Kh} (g' : TD.AA) (hb' : TD.AAb) {hb : TD.Kb}
    (hg'ne : (g' : TD.Kh) ≠ 0) (hb'ne : (hb' : TD.Kb) ≠ 0)
    (hR : D.R = adjoinInverse TD.AA g) (hR' : D'.R = adjoinInverse TD.AA (g' : TD.Kh))
    (hRb : D.Rb = adjoinInverse TD.AAb hb) (hRb' : D'.Rb = adjoinInverse TD.AAb (hb' : TD.Kb))
    (hκ' : TD.residueEquiv (Ideal.Quotient.mk _ g') = Ideal.Quotient.mk _ hb')
    (φ : D.Rb →+* O) (φ' : D'.Rb →+* O) (hag : ∀ (x : D.Rb) (x' : D'.Rb), (x : TD.Kb) = (x' : TD.Kb) → φ x = φ' x')
    (hπ : (D.πRb : TD.Kb) = ∏ k, TD.tiltCoord k ^ TD.α k) (hπ' : (D'.πRb : TD.Kb) = ∏ k, TD.tiltCoord k ^ TD.α k)
    (hφ0 : φ D.πRb ≠ 0) (hφ1 : Vp.v (φ D.πRb) < 1)
    (τ : D.S →+* O) (P : UntiltPoint Vp Λ TD.Kh t) (j : D.S →+* WittVector p O) (hτ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint.AgreesModP D φ τ) (hL : D.IsChartLift Vp P j)
    (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds Vp D.C j τ) (τ' : D'.S →+* O) (hτ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint.AgreesModP D' φ' τ') (j0 : D'.S →+* WittVector p O)
    (hj0 : D'.IsChartLift Vp P j0) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds Vp D'.C j0 τ' := by
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp
  have hκc := fun (D : DoubleChart p Λ TD.Kh kb TD.Kb) (hD : D ∈ TD.T.ch) => ReductionModUniformizer.sub_mem_span_prime_prod_of_reduction_eq (TD := TD) hD
  have hϖ' : φ' D'.πRb = φ D.πRb := (hag _ _ (hπ.trans hπ'.symm)).symm
  have E0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt D'.C τ' = φ D.πRb := (boundaryMonomialAt_eq_tiltUniformizer D' φ' τ' hτ').trans hϖ'
  obtain ⟨-, hbj, hp⟩ := span_eq_and_sub_teichmuller_mem_and_p_mem Vp D P j τ φ hL hC hτ
  have hϖI : WittVector.teichmuller p (φ D.πRb) ∈
      Ideal.span ({WittVector.teichmuller p (φ D.πRb), P.ξ} : Set (WittVector p O)) :=
    Ideal.subset_span (Set.mem_insert _ _)
  obtain ⟨hsub, -, -, hspD, hη⟩ := id hL
  obtain ⟨hsub0, -, -, hsp0, hη0⟩ := id hj0
  obtain ⟨-, ⟨e, hxs, hX⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartCoordinates.tie_of_mem_charts hD
  obtain ⟨-, ⟨e', hxs', hX'⟩, hπR', -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartCoordinates.tie_of_mem_charts hD'
  refine ⟨⟨by rw [E0]; exact hφ0, by rw [E0]; exact hφ1⟩, ?_, ?_⟩
  · intro i hi
    rw [hxs', Finset.mem_map] at hi
    obtain ⟨k, -, rfl⟩ := hi
    have hki : e k ∈ D.C.xs := by rw [hxs]; exact Finset.mem_map_of_mem _ (Finset.mem_univ k)
    have hki' : e' k ∈ D'.C.xs := by rw [hxs']; exact Finset.mem_map_of_mem _ (Finset.mem_univ k)
    have ci := hC.2.1 (e k) hki
    rw [boundaryMonomialAt_eq_tiltUniformizer D φ τ hτ, untiltNorm_congr_of_span_eq Vp hspD] at ci
    rw [E0, untiltNorm_congr_of_span_eq Vp hsp0]
    have ht : τ' (D'.C.coord (e' k)) = τ (D.C.coord (e k)) := by
      rw [hτ' _ _ (D'.hXb _ hki').symm, hτ _ _ (D.hXb _ hki).symm]
      exact (hag _ _ ((hX k).2.1.trans (hX' k).2.1.symm)).symm
    have hj : j0 (D'.C.coord (e' k)) - j (D.C.coord (e k)) ∈ Ideal.span {P.ξ} := by
      rw [← Ideal.Quotient.eq]
      apply IsFractionRing.injective (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ)
      rw [← hη0 _ _ (D'.hX _ hki').symm, ← hη _ _ (D.hX _ hki).symm]
      congr 1
      exact Subtype.ext ((hX' k).1.trans (hX k).1.symm)
    rw [ht, (hN P.ξ P.dist).2.2.2.2.2.2.1 _
      (j (D.C.coord (e k)) - WittVector.teichmuller p (τ (D.C.coord (e k))))
      (by rw [sub_sub_sub_cancel_right]; exact hj)]
    exact ci
  · intro s''
    rw [E0, span_pair_eq_of_span_singleton_eq hsp0]
    obtain ⟨y, z, hyz⟩ := (D'.modπ 1).1 s''
    obtain ⟨s', hs'⟩ : ∃ s', s' = s'' - D'.C.monomial * z := ⟨_, rfl⟩
    have hy : D'.ι y = Ideal.Quotient.mk _ s' := by
      rw [hs', map_sub, ← pow_one D'.C.monomial, ← hyz, sub_sub_cancel]
    have gP := mk_lift_eq_teichmullerModIdeal TD D D' hD hD' hR hR' hRb hRb' φ φ' hag τ P j hτ hL hC τ' hτ' hϖ' j0 hj0 hp
      (∏ i, TD.XA i ^ TD.α i) D'.C.monomial (by rw [← D'.hπ]; congr 1; exact Subtype.ext (by rw [hπR']; simp))
    have hz0 : teichmullerModIdeal _ hp (τ' D'.C.monomial) = 0 := by
      rw [StrictLogChart.monomial, map_prod_coord_pow_eq_tiltUniformizer D' φ' τ' hτ', hϖ', teichmullerModIdeal_apply, Ideal.Quotient.eq_zero_iff_mem.2 hϖI]
    obtain ⟨n, hn⟩ := exists_mul_pow_mem_of_mem_adjoinInverse g'.2 hg'ne (by rw [← hR']; exact y.2)
    obtain ⟨sa, hsa⟩ := Ideal.Quotient.mk_surjective (D'.ι ⟨((⟨_, hn⟩ : TD.AA) : TD.Kh), mem_affineRing_of_eq_adjoinInverse hR' ⟨_, hn⟩⟩)
    obtain ⟨sg, hsg⟩ := Ideal.Quotient.mk_surjective (D'.ι ⟨(g' : TD.Kh), mem_affineRing_of_eq_adjoinInverse hR' g'⟩)
    have gA := mk_lift_eq_teichmullerModIdeal TD D D' hD hD' hR hR' hRb hRb' φ φ' hag τ P j hτ hL hC τ' hτ' hϖ' j0 hj0 hp ⟨_, hn⟩ sa hsa.symm
    have gG := mk_lift_eq_teichmullerModIdeal TD D D' hD hD' hR hR' hRb hRb' φ φ' hag τ P j hτ hL hC τ' hτ' hϖ' j0 hj0 hp g' sg hsg.symm
    have hrel : s' * sg ^ n - sa ∈ Ideal.span {D'.C.definingEquation p} := by
      rw [← Ideal.Quotient.eq, map_mul, map_pow, hsg, hsa, ← hy, ← map_pow, ← map_mul]
      congr 1
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hrel
    have hFF0 : Ideal.Quotient.mk
        (Ideal.span ({WittVector.teichmuller p (φ D.πRb), P.ξ} : Set (WittVector p O)))
        (j0 (D'.C.definingEquation p)) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]
      refine Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert_of_mem _ (Set.mem_singleton _))) ?_
      rw [← hsp0]; exact Ideal.mem_span_singleton_self _
    have hτFF : τ' (D'.C.definingEquation p) = φ D.πRb * (-τ' D'.C.g) := by
      rw [StrictLogChart.definingEquation, StrictLogChart.monomial, map_sub, map_mul, map_natCast, CharP.cast_eq_zero,
        map_prod_coord_pow_eq_tiltUniformizer D' φ' τ' hτ', hϖ']; ring
    have hFF1 : teichmullerModIdeal _ hp (τ' (D'.C.definingEquation p)) = 0 := by
      rw [hτFF, map_mul, teichmullerModIdeal_apply _ hp (φ D.πRb), Ideal.Quotient.eq_zero_iff_mem.2 hϖI, zero_mul]
    have L : Ideal.Quotient.mk
          (Ideal.span ({WittVector.teichmuller p (φ D.πRb), P.ξ} : Set (WittVector p O))) (j0 s') *
        Ideal.Quotient.mk
          (Ideal.span ({WittVector.teichmuller p (φ D.πRb), P.ξ} : Set (WittVector p O))) (j0 sg) ^ n =
        Ideal.Quotient.mk
          (Ideal.span ({WittVector.teichmuller p (φ D.πRb), P.ξ} : Set (WittVector p O))) (j0 sa) := by
      have h := congrArg (fun z => Ideal.Quotient.mk
        (Ideal.span ({WittVector.teichmuller p (φ D.πRb), P.ξ} : Set (WittVector p O))) (j0 z)) hc
      simp only [map_mul, map_sub, map_pow, hFF0, mul_zero] at h
      linear_combination -h
    have R : teichmullerModIdeal _ hp (τ' s') * teichmullerModIdeal _ hp (τ' sg) ^ n = teichmullerModIdeal _ hp (τ' sa) := by
      have h := congrArg (fun z => teichmullerModIdeal _ hp (τ' z)) hc
      simp only [map_mul, map_sub, map_pow, hFF1, mul_zero] at h
      linear_combination -h
    have hu : IsUnit (teichmullerModIdeal _ hp (τ' sg)) := by
      obtain ⟨sb, hsb⟩ := Ideal.Quotient.mk_surjective (D'.ιb ⟨hb', mem_tiltAffineRing_of_eq_adjoinInverse hRb' hb'⟩)
      have h2 := hκc D' hD' g' hb' ⟨g', mem_affineRing_of_eq_adjoinInverse hR' g'⟩ ⟨hb', mem_tiltAffineRing_of_eq_adjoinInverse hRb' hb'⟩ sg sb hκ' rfl rfl hsg.symm hsb.symm
      rw [teichmullerModIdeal_eq_of_sub_mem_span D' φ' τ' hτ' _ hp (by rw [hϖ']; exact hϖI) _ sg sb hsb.symm h2]
      exact (isUnit_map_of_tiltAffineRing_eq_adjoinInverse hb' hb'ne hRb' φ').map _
    have key : Ideal.Quotient.mk
          (Ideal.span ({WittVector.teichmuller p (φ D.πRb), P.ξ} : Set (WittVector p O))) (j0 s') *
          teichmullerModIdeal _ hp (τ' sg) ^ n =
        teichmullerModIdeal _ hp (τ' s') * teichmullerModIdeal _ hp (τ' sg) ^ n := by
      rw [R, ← gA, ← gG, L]
    have h3 := (hu.pow n).mul_right_cancel key
    rw [← Ideal.Quotient.eq, ← teichmullerModIdeal_apply _ hp, show s'' = s' + D'.C.monomial * z by rw [hs']; ring]
    simp only [map_add, map_mul, h3, gP, hz0, zero_mul]

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CorrespondingLift
