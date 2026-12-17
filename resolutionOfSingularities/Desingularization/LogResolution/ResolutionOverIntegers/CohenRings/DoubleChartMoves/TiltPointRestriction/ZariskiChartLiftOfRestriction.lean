import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TiltPointRestriction.TiltPointRestriction
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.DictionaryWithoutBase.RestrictionToZariskiChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished UntiltRing UntiltField untiltRingNorm untiltFieldNorm untiltNorm)
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {jj : ℕ} {FV : EquivariantBoundaryVariety Λ KV jj}
  {TD : TiltProductData Vp Λ kb red KV t jj FV} {ek : IsSurjectiveReductionWithKernel p red t} (CD : TiltChart TD ek)

theorem v_le_of_untiltNorm_teichmuller_mul_unit_sub_le {ξ w : WittVector p O} (hξ : IsDistinguished Vp ξ) {a b ϖ : O} (hw : IsUnit w)
    (h : untiltNorm Vp ξ (WittVector.teichmuller p b * w - WittVector.teichmuller p a) ≤ Vp.v ϖ * Vp.v a) :
    Vp.v b ≤ Vp.v a := by
  obtain ⟨u1, u2, u3, -, -, -, -, -, -, u10, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hξ
  have := u3 (WittVector.teichmuller p b * w - WittVector.teichmuller p a) (WittVector.teichmuller p a)
  rw [sub_add_cancel, u2, u1, u10 w hw, mul_one, u1] at this
  exact this.trans (max_le (h.trans (mul_le_of_le_one_left' (Vp.le_one _))) le_rfl)

theorem constantCoeff_mem_span_of_mem_span_pair {ξ x : WittVector p O} {ϖ : O}
    (h : WittVector.constantCoeff (p := p) (R := O) ξ ∈ Ideal.span {ϖ})
    (hx : x ∈ Ideal.span ({WittVector.teichmuller p ϖ, ξ} : Set (WittVector p O))) :
    WittVector.constantCoeff (p := p) (R := O) x ∈ Ideal.span {ϖ} := by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hx
  rw [map_add, map_mul, map_mul, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller]
  exact add_mem (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)) (Ideal.mul_mem_left _ _ h)

theorem exists_eq_mul_of_untiltNorm_teichmuller_mul_unit_sub_le {ξ w : WittVector p O} (hξ : IsDistinguished Vp ξ) {a b ϖ : O} (hw : IsUnit w)
    (hc : WittVector.constantCoeff (p := p) (R := O) ξ ∈ Ideal.span {ϖ}) (ha : a ≠ 0)
    (h : untiltNorm Vp ξ (WittVector.teichmuller p b * w - WittVector.teichmuller p a) ≤ Vp.v ϖ * Vp.v a) :
    ∃ c, b = a * c ∧ c * WittVector.constantCoeff (p := p) (R := O) w - 1 ∈ Ideal.span {ϖ} := by
  obtain ⟨c, rfl⟩ := Vp.dvd_of_le _ _ (v_le_of_untiltNorm_teichmuller_mul_unit_sub_le hξ hw h)
  obtain ⟨u1, u2, -, u4, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hξ
  rw [map_mul, mul_assoc, ← mul_sub_one, u2, u1, mul_comm] at h
  have := constantCoeff_mem_span_of_mem_span_pair hc ((u4 _ _).1 (le_of_mul_le_mul_right h (pos_iff_ne_zero.2 fun e => ha (Vp.eq_zero _ e))))
  rw [map_sub, map_mul, map_one, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller] at this
  exact ⟨c, rfl, this⟩

theorem v_eq_one_left_of_v_mul_eq_one {a b : O} (h : Vp.v (a * b) = 1) : Vp.v a = 1 :=
  le_antisymm (Vp.le_one a) (by rw [← h, map_mul]; exact mul_le_of_le_one_right' (Vp.le_one b))

theorem constantCoeff_monomial_mem_span_prod_pow {n : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S} {j : S →+* WittVector p O} {τ₀ : Fin n → O}
    (hL : IsLift Vp C j τ₀) {σ : Fin n → O} (h : ∀ i ∈ C.xs, Vp.v (τ₀ i) ≤ Vp.v (σ i)) :
    WittVector.constantCoeff (p := p) (R := O) (j C.monomial) ∈ Ideal.span {∏ i, σ i ^ C.α i} := by
  obtain ⟨w, hw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift.exists_map_monomial_eq_teichmuller_mul_of_isLift Vp _ j τ₀ hL
  rw [hw, map_mul, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller]
  refine Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.2 (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_))
  by_cases hi : i ∈ C.xs
  · exact pow_dvd_pow_of_dvd (Vp.dvd_of_le _ _ (h i hi)) _
  · rw [C.α_zero i hi, pow_zero, pow_zero]

theorem constantCoeff_definingEquation_mem_span_boundaryMonomialAt {n : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S} {j : S →+* WittVector p O} {τ₀ : Fin n → O}
    (hL : IsLift Vp C j τ₀) {τ : S →+* O} (hC : Corresponds Vp C j τ) :
    WittVector.constantCoeff (p := p) (R := O) (j (C.definingEquation p)) ∈ Ideal.span {boundaryMonomialAt C τ} := by
  have h := constantCoeff_monomial_mem_span_prod_pow hL (σ := fun i => τ (C.coord i)) fun i hi => by
    obtain ⟨w, hw, e⟩ := hL.1 i hi
    exact v_le_of_untiltNorm_teichmuller_mul_unit_sub_le (liftEquationIsDistinguished Vp _ _ C j τ₀ hL) hw (e ▸ hC.2.1 i hi)
  rw [StrictLogChart.definingEquation, map_sub, map_sub, map_natCast, map_natCast, CharP.cast_eq_zero, zero_sub, map_mul, map_mul]
  exact neg_mem (Ideal.mul_mem_right _ _ h)

theorem v_eq_one_of_isUnit {τ : CD.D.S →+* O} (hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTiltPoint Vp CD.D.C τ) {x : CD.D.R} (hx : IsUnit x) {s : CD.D.S}
    (hs : Ideal.Quotient.mk _ s = CD.D.ι x) : Vp.v (τ s) = 1 := by
  obtain ⟨y, hy⟩ := (hx.map CD.D.ι).exists_right_inv
  obtain ⟨s', rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← hs, ← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq] at hy
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hy
  have e := congrArg τ hc
  simp only [StrictLogChart.definingEquation, map_sub, map_mul, map_one, map_natCast, CharP.cast_eq_zero, ← monomialValue_eq_apply] at e
  exact v_eq_one_left_of_v_mul_eq_one (b := τ s') (valuation_eq_one_of_sub_mem_span Vp hT.2 (map_one _) (Ideal.mem_span_singleton'.2 ⟨-(τ c * τ CD.D.C.g), by linear_combination e⟩))

theorem exists_zariskiChart_isChartLift_of_isRestriction (hAC : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) {P : UntiltPoint Vp Λ KV t} {P' : UntiltPoint Vp Λ TD.Kh t} (hR : UntiltPointRestriction.IsRestriction TD.ι P' P)
    {j : CD.D.S →+* WittVector p O} (hj : CD.D.IsChartLift Vp P' j) :
    ∃ (jz : CD.zc.S →+* WittVector p O) (τ₀ : Fin CD.zc.n → O), IsChartLift CD.zc (AlgHom.id Λ KV) P jz τ₀ ∧
      ∀ s, jz s - j (CD.P.Φ s) ∈ Ideal.span {j (CD.D.C.definingEquation p)} := by
  obtain ⟨hm, ⟨τ₁, hL⟩, hd, hsp, hη⟩ := hj
  obtain ⟨N, hN0, hle, hadd, hN⟩ := exists_norm_affineRing_of_isDistinguished Vp CD.D j hd
  obtain ⟨c1, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp _ hd
  obtain ⟨u1, u2, -, -, u5, -, -, -, -, u10, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hd
  let U : WittVector p O →* ℝ≥0 := ⟨⟨untiltNorm Vp (j (CD.D.C.definingEquation p)), u10 1 isUnit_one⟩, u2⟩
  have hπ : N CD.D.πR = Vp.v (∏ i, τ₁ i ^ CD.D.C.α i) := by
    rw [hN _ _ CD.D.hπ.symm, map_prod]
    show U (j (∏ i, _)) = _
    rw [map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, map_pow, map_pow]
    by_cases hi : i ∈ CD.D.C.xs
    · obtain ⟨w, hw, e⟩ := hL.1 i hi
      rw [e, show U (WittVector.teichmuller p (τ₁ i) * w) = Vp.v (τ₁ i) from
        (u2 _ _).trans (by rw [u1, u10 w hw, mul_one])]
    · rw [CD.D.C.α_zero i hi, pow_zero, pow_zero]
  have h := (norm_prod_coord_pow_eq_norm_uniformizer CD N hN0 hle hadd).trans hπ
  obtain ⟨jz, τ₀, hLz, hz, -⟩ := existsLiftOfPoint Vp _ _ hAC CD.zc.C _ ((Ideal.Quotient.mk _).comp (j.comp CD.P.Φ)) hd (by
      have e := CD.P.hΦ 0 0 (CD.zc.C.definingEquation p) (by simp) (by
        rw [map_zero]; exact (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)).symm)
      rw [map_zero] at e
      obtain ⟨c, hc'⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 e.symm)
      refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
      rw [RingHom.comp_apply, ← hc', map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    (fun i hi h0 => hL.2.1 (Vp.eq_zero _ (by
      rw [← h, map_prod, map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [map_pow, map_pow, hN _ _ (toChartQuotient_zariskiCoord CD i).symm, (u5 (j (CD.P.Φ (CD.zc.C.coord i)))).2 (Ideal.Quotient.eq_zero_iff_mem.1 h0),
        zero_pow (Nat.one_le_iff_ne_zero.1 (CD.zc.C.α_pos _ hi))])))
    (by
      rw [RingHom.comp_apply, c1, RingHom.comp_apply, ← hN (chartRingHom CD (∏ i, CD.zc.xA i ^ CD.zc.C.α i)) _
        (CD.P.hΦ _ _ _ rfl (by simp [CD.zc.hx])).symm, h]
      exact hL.2.2)
  have hc : ∀ s, jz s - j (CD.P.Φ s) ∈ Ideal.span {j (CD.D.C.definingEquation p)} := fun s => Ideal.Quotient.eq.1 (hz s)
  obtain ⟨ξ, hξ, R, η, _, _, _⟩ := P
  obtain ⟨ξ', hξ', R', η', _, _, _⟩ := P'
  obtain ⟨e, hcom, hη'⟩ := hR
  dsimp only at e hcom hm hsp hη hη'
  subst e
  have key : ∀ (a : CD.zc.A) s, Ideal.Quotient.mk _ s = CD.zc.fch.ι a → ∃ h : (a : KV) ∈ R,
      algebraMap (UntiltRing Vp ξ) (UntiltField Vp ξ) (Ideal.Quotient.mk _ (jz s)) = η ⟨_, h⟩ := fun a s hs => by
    have ha : (a : KV) ∈ R := by rw [hcom]; exact hm (chartRingHom CD a)
    exact ⟨ha, (congrArg (algebraMap (UntiltRing Vp ξ) _) (Ideal.Quotient.eq.2 (hsp ▸ hc s))).trans
      ((hη (chartRingHom CD a) _ (CD.P.hΦ a (chartRingHom CD a) s rfl hs.symm).symm).symm.trans (hη' _ ha (hm (chartRingHom CD a))).symm)⟩
  refine ⟨jz, τ₀, ⟨fun a ha => ?_, hLz, key⟩, hc⟩
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (CD.zc.fch.ι ⟨a, ha⟩)
  obtain ⟨h1, h2⟩ := key ⟨a, ha⟩ s hs
  refine ⟨h1, ?_⟩
  refine (dif_pos h1).le.trans ?_
  exact_mod_cast ((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp _ hξ).2.2.2.2.2.2 _).2 ⟨_, h2⟩
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.DictionaryWithoutBase.RestrictionToZariskiChart
