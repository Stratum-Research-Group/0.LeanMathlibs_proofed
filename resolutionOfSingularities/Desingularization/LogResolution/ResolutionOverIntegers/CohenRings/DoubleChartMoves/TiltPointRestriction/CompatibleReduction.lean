import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TiltPointRestriction.ZariskiChartLiftOfRestriction
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.DictionaryWithoutBase
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.DictionaryWithoutBase.RestrictionToZariskiChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)

theorem reductionLink_of_liesOver {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
    (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] : ReductionLinkOfLiesOver Vp Λ kb := by
  classical
  intro red mt t KV _ _ _ jj F FV V TD ek CD K _ _ E hp hS ζ P hζ _ ⟨P', τP, hRU, hIsRestriction, D', hD', hC'⟩
  have hib : ∀ x : CD.D.Rb, E.ib (x : TD.Kb) ∈ E.A := fun x => by
    rw [E.A_eq]; exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, x.2, rfl⟩))
  have hAR : E.A ≤ ζ.R := by
    obtain ⟨⟨q, -, hq⟩, -⟩ := hζ
    rw [hq]; exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hR : ∀ x : CD.D.Rb, (x : TD.Kb) ∈ τP.R := fun x => by rw [hIsRestriction.1]; exact hAR (hib x)
  have inj : Function.Injective (algebraMap O (FractionRing O)) :=
    IsLocalization.injective (FractionRing O) (le_refl (nonZeroDivisors O))
  obtain ⟨ζA, hζA⟩ : ∃ ζA : E.A →+* O, ∀ a, algebraMap O (FractionRing O) (ζA a) = ζ.η ⟨a, hAR a.2⟩ :=
    ⟨codRestrictToRing (ζ.η.comp (Subalgebra.inclusion hAR).toRingHom) fun a => (hζ.2.1 a).imp fun c h => h.2, fun a => algebraMap_restrictCodomain_eq _ _ a⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : CD.D.Rb →+* O, ∀ x, φ x = ζA ⟨_, hib x⟩ :=
    ⟨ζA.comp ((E.ib.toRingHom.comp CD.D.Rb.val.toRingHom).codRestrict E.A hib), fun _ => rfl⟩
  have hφ' : ∀ x, algebraMap O (FractionRing O) (φ x) = τP.η ⟨x, hR x⟩ := fun x => by
    rw [hφ, hζA]; exact (hIsRestriction.2 _ _ _).symm
  have hv : ∀ x : CD.D.Rb, τP.seminorm x = Vp.v (φ x) := fun x => by
    rw [TiltPoint.seminorm, dif_pos (hR x), ← ExistsChartFormOfTiltPoint.norm_algebraMap, hφ']
  have hπA : ζA E.πA = φ CD.D.πRb := by rw [hφ]; exact congrArg ζA (Subtype.ext E.hπA)
  obtain ⟨c, ⟨_, hc⟩, hc0, hc1⟩ := hζ.2.2
  have hπ : φ CD.D.πRb = c := hπA.symm.trans (inj ((hζA _).trans hc))
  have hτ0 := existsChartFormOfTiltPoint Vp Λ TD.Kh kb TD.Kb TD.T.red CD.D τP (TD.T.compat _ CD.mem) hR
    (fun x => by rw [hv]; exact_mod_cast Vp.le_one _)
    (by rw [hv, hπ]; exact_mod_cast pos_iff_ne_zero.2 fun h => hc0 (Vp.eq_zero _ h)) (by rw [hv, hπ]; exact_mod_cast hc1)
  obtain ⟨j, τ, hj, ⟨_, hT, hτ'⟩, hC⟩ := TD.T.indep D' hD' CD.D CD.mem P' τP hC' (by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
      TD.clauses
    exact (h CD.D CD.mem D' hD' P' τP hC').2 hτ0) hτ0
  have hτφ : ∀ x s, Ideal.Quotient.mk _ s = CD.D.ιb x → τ s = φ x := fun x s h =>
    inj ((hτ' x s h).symm.trans (hφ' x).symm)
  obtain ⟨jz, τ₀, hL, hz⟩ := exists_zariskiChart_isChartLift_of_isRestriction CD hS.2.2.2.2.2.2.2.2.2.1 hRU hj
  obtain ⟨-, ⟨τ₁, hL1⟩, hd, -⟩ := hj
  have hF := constantCoeff_definingEquation_mem_span_boundaryMonomialAt hL1 hC
  have hjc : ∀ s, WittVector.constantCoeff (j s) - τ s ∈ Ideal.span {boundaryMonomialAt CD.D.C τ} := fun s => by
    have := constantCoeff_mem_span_of_mem_span_pair hF (hC.2.2 s)
    rwa [map_sub, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller] at this
  have hcz : ∀ s, WittVector.constantCoeff (jz s) - τ (CD.P.Φ s) ∈ Ideal.span {boundaryMonomialAt CD.D.C τ} := fun s => by
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (hz s)
    have := add_mem (Ideal.mul_mem_left _ (WittVector.constantCoeff b) hF) (hjc (CD.P.Φ s))
    rwa [← map_mul, hb, map_sub, sub_add_sub_cancel] at this
  have hxs : ∀ k, coordIndex CD k ∈ CD.D.C.xs := fun k => (CD.P.hσX _ k (CD.P.σ.apply_symm_apply _)).2
  obtain ⟨ξ, h1, hJ⟩ : ∃ ξ : Fin CD.zc.n → O, (∀ l ∉ CD.P.J, ξ l = 1) ∧
      ∀ k hk, ξ (CD.P.μ ⟨k, hk⟩).1 = τ (CD.D.C.coord (coordIndex CD k)) :=
    ⟨fun l => if h : l ∈ CD.P.J then τ (CD.D.C.coord (coordIndex CD (CD.P.μ.symm ⟨l, h⟩).1)) else 1, fun l h => dif_neg h,
      fun k hk => by simp⟩
  have hvv := valuation_uniformizer_eq_valuation_monomial CD hT ξ h1 hJ
  have hsp : Ideal.span {boundaryMonomialAt CD.D.C τ} = Ideal.span {admissibleMonomial CD.zc.C ξ} :=
    le_antisymm (Ideal.span_singleton_le_span_singleton.2 (Vp.dvd_of_le _ _ hvv.ge))
      (Ideal.span_singleton_le_span_singleton.2 (Vp.dvd_of_le _ _ hvv.le))
  have hlam : ∀ k (hk : k ∈ CD.P.I), Vp.v (ξ (CD.P.μ ⟨k, hk⟩).1) = Vp.v (τ₀ (CD.P.μ ⟨k, hk⟩).1) ∧
      ∃ l, l * WittVector.constantCoeff (jz (CD.zc.C.coord (CD.P.μ ⟨k, hk⟩).1)) = ξ (CD.P.μ ⟨k, hk⟩).1 ∧
        τ (CD.D.C.coord (CD.P.σ.symm (Sum.inr (Sum.inr (Sum.inl ⟨k, hk⟩))))) - l ∈ Ideal.span {boundaryMonomialAt CD.D.C τ} := fun k hk => by
    have hl := CD.P.hσlam _ ⟨k, hk⟩ (CD.P.σ.apply_symm_apply _)
    generalize CD.D.C.coord (CD.P.σ.symm (Sum.inr (Sum.inr (Sum.inl ⟨k, hk⟩)))) = sl at hl ⊢
    have hu := isUnit_of_valuation_constantCoeff_eq_one Vp (valuation_eq_one_of_sub_mem_span Vp hT.2 (v_eq_one_of_isUnit CD hT (CD.P.hlam k hk).1 hl.symm) (hjc sl))
    have e := congrArg CD.D.ι (zariskiCoord_mul_eq_coord CD k hk)
    rw [map_mul, toChartQuotient_zariskiCoord, hl, CD.D.hX _ (hxs k), ← map_mul, Ideal.Quotient.eq] at e
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 e
    obtain ⟨b', hb'⟩ := Ideal.mem_span_singleton'.1 (hz (CD.zc.C.coord (CD.P.μ ⟨k, hk⟩).1))
    obtain ⟨w, hw, ew⟩ := hL.2.1.1 _ (CD.P.hJ (CD.P.μ ⟨k, hk⟩).2)
    have e2 := congrArg j hb
    rw [map_mul, map_sub, map_mul] at e2
    obtain ⟨c, hc, hc'⟩ := exists_eq_mul_of_untiltNorm_teichmuller_mul_unit_sub_le hd (hw.mul hu) hF (a := τ (CD.D.C.coord (coordIndex CD k))) (b := τ₀ (CD.P.μ ⟨k, hk⟩).1)
      (fun h => hT.1 (Finset.prod_eq_zero (Finset.mem_univ (coordIndex CD k)) (by
        rw [h, zero_pow (Nat.one_le_iff_ne_zero.1 (CD.D.C.α_pos _ (hxs k)))])))
      (((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hd).2.2.2.2.2.2.1 _ _ (Ideal.mem_span_singleton'.2 ⟨j b + b' * j sl, by
        rw [ew] at hb'; linear_combination e2 + j sl * hb'⟩)).trans_le (hC.2.1 _ (hxs k)))
    rw [map_mul, ← mul_assoc] at hc'
    have hv1 := v_eq_one_left_of_v_mul_eq_one (valuation_eq_one_of_sub_mem_span Vp hT.2 (map_one _) hc')
    obtain ⟨l, hl1⟩ : c * WittVector.constantCoeff w ∣ 1 := Vp.dvd_of_le _ _ (by rw [hv1, map_one])
    refine ⟨by rw [hc, hJ, map_mul, v_eq_one_left_of_v_mul_eq_one hv1, mul_one], l, by
      rw [ew, map_mul, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller, hc, hJ]; linear_combination (-τ (CD.D.C.coord (coordIndex CD k))) * hl1, ?_⟩
    have := sub_mem (Ideal.mul_mem_left _ l hc') (hjc sl)
    convert this using 1
    linear_combination (WittVector.constantCoeff (j sl)) * hl1
  have hA : IsAdmissible Vp CD.zc.C τ₀ ξ := fun i hi => by
    by_cases hi' : i ∈ CD.P.J
    · obtain ⟨⟨k, hk⟩, hki⟩ := CD.P.μ.surjective ⟨i, hi'⟩
      obtain rfl : (CD.P.μ ⟨k, hk⟩).1 = i := congrArg Subtype.val hki
      exact (hlam k hk).1
    · obtain ⟨x, hx, e⟩ := CD.P.unitJ i hi hi'
      obtain ⟨w, -, ew⟩ := hL.2.1.1 i hi
      have := valuation_eq_one_of_sub_mem_span Vp hT.2 (v_eq_one_of_isUnit CD hT hx (CD.P.hΦ _ x _ e (CD.zc.hx i)).symm) (hcz (CD.zc.C.coord i))
      rw [ew, map_mul, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller] at this
      rw [h1 i hi', map_one, v_eq_one_left_of_v_mul_eq_one this]
  have hXb : ∀ a, ((CD.xbD (coordIndex CD a) : CD.D.Rb) : TD.Kb) = TD.tiltCoord a := (tiltChartCoordinatesCompatible Vp Λ kb red t FV TD ek CD).1
  obtain ⟨ζb, hζb⟩ : ∃ ζb : E.A ⧸ Ideal.span {E.πA} →+* O ⧸ Ideal.span {admissibleMonomial CD.zc.C ξ},
      ∀ a, ζb (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (ζA a) :=
    ⟨Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp ζA) fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
      rw [map_mul, hπA, ← hτφ _ _ CD.D.hπb.symm, ← monomialValue_eq_apply, ← hsp]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _), fun _ => rfl⟩
  have hρ : ∀ e x, CD.q e = Ideal.Quotient.mk _ x → ζb.comp E.sπ e = Ideal.Quotient.mk _ (φ x) := fun e x h => by
    rw [RingHom.comp_apply, E.hsπ e x (hib x) h, hζb, hφ]
  refine ⟨jz, τ₀, ξ, fun e => τ (CD.D.C.coord (coordIndex CD ((Fintype.equivFin _).symm e : {i // i ∉ CD.P.I}).1)), ζb.comp E.sπ,
    hL, h1, fun e => ?_, hA, fun a => ?_, ⟨fun s => ?_, fun i => ?_, fun e => ?_⟩, fun e a c h ⟨_, hc⟩ => ?_⟩
  · obtain ⟨x, hx, hu⟩ := CD.P.unitX _ ((Fintype.equivFin _).symm e : {i // i ∉ CD.P.I}).2
    refine v_eq_one_of_isUnit CD hT hu (((CD.D.hX _ (hxs _)).symm).trans (congrArg CD.D.ι (Subtype.ext ?_)))
    rw [hx]; exact (CD.P.hσX _ _ (CD.P.σ.apply_symm_apply _)).1
  · have : Sum.elim (fun l : CD.P.J => ξ l.1) (fun e => τ (CD.D.C.coord (coordIndex CD ((Fintype.equivFin _).symm e :
        {i // i ∉ CD.P.I}).1))) (CD.P.componentLabel a) = φ (CD.xbD (coordIndex CD a)) := by
      rw [← hτφ _ _ (CD.hxbD _).symm]
      by_cases ha : a ∈ CD.P.I
      · simp [ProductDoubleChartOverData.componentLabel, Equiv.sumCompl_symm_apply_of_pos (p := (· ∈ CD.P.I)) ha, hJ]
      · simp [ProductDoubleChartOverData.componentLabel, Equiv.sumCompl_symm_apply_of_neg (p := (· ∈ CD.P.I)) ha]
    rw [this, ← hXb a]
    exact ⟨hAR (hib _), by rw [hφ, hζA]⟩
  · obtain ⟨r, y, hr⟩ := (CD.zc.fch.modπ 1).1 s
    have h0 : CD.zc.fch.ι r = Ideal.Quotient.mk _ (s - CD.zc.C.monomial ^ 1 * y) := by rw [map_sub, ← hr]; ring
    obtain ⟨xb, hxb⟩ := ChartCoordinates.exists_correspondModUniformizer CD.g_ne CD.hR CD.hb_ne CD.hRb (chartRingHom CD r)
    have e : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartRing p CD.zc.C CD.P.J CD.P.numUnmatched s = ofChartAlgebra p CD.zc CD.P.J CD.P.numUnmatched r := by
      simp only [ofChartAlgebra, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartRing, reductionModPMonomial, RingHom.comp_apply, h0, factorToModPMonomial, Ideal.Quotient.factor_mk]
      congr 2
      refine Ideal.Quotient.eq.2 (Ideal.mem_span_pair.2 ⟨0, y, ?_⟩)
      simp [StrictLogChart.monomial, mul_comm]
    rw [e, hρ _ _ (CD.q_S r xb hxb), Ideal.Quotient.eq]
    have hx : WittVector.constantCoeff (jz CD.zc.C.monomial) ∈ Ideal.span {admissibleMonomial CD.zc.C ξ} :=
      constantCoeff_monomial_mem_span_prod_pow hL.2.1 (σ := ξ) fun i hi => (hA i hi).ge
    have h2 := sub_mem (lift_sub_mem_span_of_correspondModUniformizer CD hτφ hxb (CD.P.hΦ r _ _ rfl h0).symm) (hcz (s - CD.zc.C.monomial ^ 1 * y))
    rw [hsp, map_sub jz, map_sub WittVector.constantCoeff, map_mul jz, map_mul WittVector.constantCoeff, pow_one] at h2
    obtain ⟨a1, e1⟩ := Ideal.mem_span_singleton'.1 h2
    obtain ⟨a2, e2⟩ := Ideal.mem_span_singleton'.1 hx
    exact Ideal.mem_span_singleton'.2 ⟨a1 - a2 * WittVector.constantCoeff (jz y), by
      linear_combination e1 - WittVector.constantCoeff (jz y) * e2⟩
  · obtain ⟨⟨k, hk⟩, rfl⟩ := CD.P.μ.surjective i
    obtain ⟨l, e1, e2⟩ := (hlam k hk).2
    obtain ⟨xb, hxb⟩ := ChartCoordinates.exists_correspondModUniformizer CD.g_ne CD.hR CD.hb_ne CD.hRb (CD.P.lam k)
    refine ⟨l, e1, (hρ _ _ (CD.q_lam k hk xb hxb)).trans (Ideal.Quotient.eq.2 ?_)⟩
    have := add_mem (lift_sub_mem_span_of_correspondModUniformizer CD hτφ hxb (CD.P.hσlam _ ⟨k, hk⟩ (CD.P.σ.apply_symm_apply _)).symm) e2
    rwa [sub_add_sub_cancel, hsp] at this
  · have hq := CD.q_X _ ((Fintype.equivFin _).symm e : {i // i ∉ CD.P.I}).2 _ (hXb _)
    rw [Subtype.coe_eta, Equiv.apply_symm_apply] at hq
    rw [hρ _ _ hq, ← hτφ _ _ (CD.hxbD _).symm]
  · rw [RingHom.comp_apply, ← h, hζb, inj ((hζA a).trans hc)]

theorem liesOver_iff_hasCompatibleReduction {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
    (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] : LiesOverIffHasCompatibleReduction Vp Λ kb :=
  fun red _ t _ _ _ _ _ F FV V TD ek CD K _ _ E hp hS ζ P hζ hP =>
    ⟨reductionLink_of_liesOver Vp Λ kb red t F FV V TD ek CD K E hp hS ζ P hζ hP, liesOver_of_reductionLink Vp Λ kb red t F FV V TD ek CD K E hp hS ζ P hζ hP⟩
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.DictionaryWithoutBase
