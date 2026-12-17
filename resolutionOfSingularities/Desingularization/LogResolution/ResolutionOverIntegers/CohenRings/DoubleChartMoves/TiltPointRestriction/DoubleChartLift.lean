import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TiltPointRestriction.UniformizerMonomialNorm
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.DictionaryWithoutBase.RestrictionToZariskiChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished UntiltRing UntiltField untiltRingNorm untiltFieldNorm untiltNorm)
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {jj : ℕ} {FV : EquivariantBoundaryVariety Λ KV jj}
  {TD : TiltProductData Vp Λ kb red KV t jj FV} {ek : IsSurjectiveReductionWithKernel p red t} (CD : TiltChart TD ek)

theorem exists_eq_of_mem_logCoords {l : Fin CD.D.n} (hl : l ∈ CD.D.C.xs) : ∃ k, coordIndex CD k = l := by
  obtain ⟨-, ⟨e', he, -⟩, -⟩ := ChartCoordinates.tie_of_mem_charts CD.mem
  have h : Finset.univ.map ⟨coordIndex CD, fun a b h => Sum.inl_injective (CD.P.σ.symm.injective h)⟩ = CD.D.C.xs :=
    Finset.eq_of_subset_of_card_le (fun x hx => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hx
      exact (CD.P.hσX _ k (CD.P.σ.apply_symm_apply _)).2) (by rw [he]; simp)
  rw [← h] at hl
  obtain ⟨k, -, hk⟩ := Finset.mem_map.1 hl
  exact ⟨k, hk⟩

theorem toChartQuotient_zariskiCoord (l) : CD.D.ι (chartRingHom CD (CD.zc.xA l)) = Ideal.Quotient.mk _ (CD.P.Φ (CD.zc.C.coord l)) :=
  CD.P.hΦ _ _ _ rfl (CD.zc.hx l)

variable {φ : CD.D.Rb →+* O} {τ : CD.D.S →+* O} {jz : CD.zc.S →+* WittVector p O} {τ₀ ξ : Fin CD.zc.n → O} {ξe : Fin CD.P.numUnmatched → O}
  {ρ : TorsorAlgebra p CD.zc.C CD.P.J CD.P.numUnmatched →+* O ⧸ Ideal.span {admissibleMonomial CD.zc.C ξ}}

theorem constantCoeff_sub_mem_span_monomialValue (hτ : ∀ x s, Ideal.Quotient.mk _ s = CD.D.ιb x → τ s = φ x) (hL : IsLift Vp CD.zc.C jz τ₀)
    (hA : IsAdmissible Vp CD.zc.C τ₀ ξ) (hsp : Ideal.span {admissibleMonomial CD.zc.C ξ} = Ideal.span {boundaryMonomialAt CD.D.C τ})
    (hE : IsReductionOnTorsorAlgebra CD.zc.C CD.P.J jz ξ ξe (admissibleMonomial CD.zc.C ξ) ρ)
    (hρ : ∀ e x, CD.q e = Ideal.Quotient.mk _ x → ρ e = Ideal.Quotient.mk _ (φ x)) (s : CD.zc.S) :
    WittVector.constantCoeff (p := p) (R := O) (jz s) - τ (CD.P.Φ s) ∈ Ideal.span {boundaryMonomialAt CD.D.C τ} := by
  have key : ∀ (a : CD.zc.A) s₀, CD.zc.fch.ι a = Ideal.Quotient.mk _ s₀ →
      WittVector.constantCoeff (p := p) (R := O) (jz s₀) - τ (CD.P.Φ s₀) ∈ Ideal.span {boundaryMonomialAt CD.D.C τ} :=
    fun a s₀ h => by
    obtain ⟨xb, hxb⟩ := ChartCoordinates.exists_correspondModUniformizer CD.g_ne CD.hR CD.hb_ne CD.hRb (chartRingHom CD a)
    have e : ofChartAlgebra p CD.zc CD.P.J CD.P.numUnmatched a = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartRing p CD.zc.C CD.P.J CD.P.numUnmatched s₀ := by
      simp only [ofChartAlgebra, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartRing, reductionModPMonomial, RingHom.comp_apply, h, factorToModPMonomial, Ideal.Quotient.factor_mk]
    have h1 := Ideal.Quotient.eq.1 ((hE.1 s₀).symm.trans (e ▸ hρ _ _ (CD.q_S a xb hxb)))
    rw [hsp] at h1
    have := add_mem h1 (lift_sub_mem_span_of_correspondModUniformizer CD hτ hxb (CD.P.hΦ a _ s₀ rfl h).symm)
    rwa [sub_add_sub_cancel] at this
  have hx : WittVector.constantCoeff (p := p) (R := O) (jz CD.zc.C.monomial) ∈ Ideal.span {boundaryMonomialAt CD.D.C τ} := by
    obtain ⟨w, hw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift.exists_map_monomial_eq_teichmuller_mul_of_isLift Vp _ jz τ₀ hL
    rw [hw, map_mul, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller, ← hsp]
    refine Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.2 (Vp.dvd_of_le _ _ (le_of_eq ?_)))
    rw [admissibleMonomial, map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ CD.zc.C.xs
    · rw [map_pow, map_pow, hA i hi]
    · rw [CD.zc.C.α_zero i hi, pow_zero, pow_zero]
  have hx' := key (∏ i, CD.zc.xA i ^ CD.zc.C.α i) CD.zc.C.monomial (by simp [StrictLogChart.monomial, CD.zc.hx])
  obtain ⟨r, y, hr⟩ := (CD.zc.fch.modπ 1).1 s
  have h1 := key r (s - CD.zc.C.monomial ^ 1 * y) (by rw [map_sub, ← hr]; ring)
  have h2 := add_mem (add_mem h1 (Ideal.mul_mem_right
    (WittVector.constantCoeff (p := p) (R := O) (jz y) - τ (CD.P.Φ y)) _ hx))
    (Ideal.mul_mem_right (τ (CD.P.Φ y)) _ hx')
  convert h2 using 1
  simp only [map_sub, map_mul, pow_one]; ring

theorem exists_isUnit_mul_eq_teichmuller (hL : IsLift Vp CD.zc.C jz τ₀) (hA : IsAdmissible Vp CD.zc.C τ₀ ξ) (l : ↥CD.P.J) :
    ∃ u : WittVector p O, IsUnit u ∧ jz (CD.zc.C.coord l.1) * u = WittVector.teichmuller p (ξ l.1) ∧
      WittVector.constantCoeff (p := p) (R := O) (jz (CD.zc.C.coord l.1)) ≠ 0 := by
  have hl := CD.P.hJ l.2
  obtain ⟨w, hw, e⟩ := hL.1 _ hl
  obtain ⟨c, hc⟩ := Vp.dvd_of_le _ _ (hA _ hl).le
  obtain ⟨wi, hwi⟩ := hw.exists_right_inv
  have h0 : Vp.v (τ₀ l.1) ≠ 0 := fun h => hL.2.1 (Finset.prod_eq_zero (Finset.mem_univ l.1) (by
    rw [Vp.eq_zero _ h, zero_pow (Nat.one_le_iff_ne_zero.1 (CD.zc.C.α_pos _ hl))]))
  have hc1 : Vp.v c = 1 := mul_left_cancel₀ h0 (by rw [← map_mul, ← hc, hA _ hl, mul_one])
  refine ⟨WittVector.teichmuller p c * wi,
    (isUnit_of_valuation_constantCoeff_eq_one Vp (by rwa [Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller])).mul (IsUnit.of_mul_eq_one_right _ hwi), ?_,
    fun h => h0 ?_⟩
  · rw [e, hc, map_mul]
    linear_combination (WittVector.teichmuller p (τ₀ l.1) * WittVector.teichmuller p c) * hwi
  · have h2 := congrArg (WittVector.constantCoeff (p := p) (R := O)) hwi
    rw [e, map_mul, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller] at h
    rw [map_mul, map_one] at h2
    rw [show τ₀ l.1 = 0 by
      linear_combination WittVector.constantCoeff (p := p) (R := O) wi * h - τ₀ l.1 * h2, map_zero]

theorem exists_lift_doubleChart_of_isTiltPoint (hτ : ∀ x s, Ideal.Quotient.mk _ s = CD.D.ιb x → τ s = φ x) (hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTiltPoint Vp CD.D.C τ)
    (hL : IsLift Vp CD.zc.C jz τ₀) (hA : IsAdmissible Vp CD.zc.C τ₀ ξ) (h1 : ∀ l ∉ CD.P.J, ξ l = 1)
    (hJ : ∀ k hk, ξ (CD.P.μ ⟨k, hk⟩).1 = τ (CD.D.C.coord (coordIndex CD k)))
    (hE : IsReductionOnTorsorAlgebra CD.zc.C CD.P.J jz ξ ξe (admissibleMonomial CD.zc.C ξ) ρ)
    (hρ : ∀ e x, CD.q e = Ideal.Quotient.mk _ x → ρ e = Ideal.Quotient.mk _ (φ x)) :
    ∃ j : CD.D.S →+* WittVector p O, IsLift Vp CD.D.C j (fun l => τ (CD.D.C.coord l)) ∧ IsDistinguished Vp (j (CD.D.C.definingEquation p)) ∧
      Corresponds Vp CD.D.C j τ ∧ ∀ s, j (CD.P.Φ s) - jz s ∈ Ideal.span {j (CD.D.C.definingEquation p)} := by
  have hv := valuation_uniformizer_eq_valuation_monomial CD hT ξ h1 hJ
  have hsp : Ideal.span {admissibleMonomial CD.zc.C ξ} = Ideal.span {boundaryMonomialAt CD.D.C τ} :=
    le_antisymm (Ideal.span_singleton_le_span_singleton.2 (Vp.dvd_of_le _ _ hv.le))
      (Ideal.span_singleton_le_span_singleton.2 (Vp.dvd_of_le _ _ hv.ge))
  have hc := constantCoeff_sub_mem_span_monomialValue CD hτ hL hA hsp hE hρ
  choose u hu hue hne using exists_isUnit_mul_eq_teichmuller CD hL hA
  obtain ⟨j, hjt, hj⟩ := exists_wittLift_of_coord_congr Vp CD.D.C τ hT.1 hT.2
    (fun l => Sum.elim (fun _ => WittVector.teichmuller p (τ (CD.D.C.coord l)))
    (Sum.elim (fun l' => jz (CD.zc.C.coord l'.1))
      (Sum.elim (fun i => u (CD.P.μ i)) fun _ => WittVector.teichmuller p (τ (CD.D.C.coord l))))
    (CD.P.σ l)) fun l => by
      rcases h : CD.P.σ l with k | l' | i | k <;> simp only [Sum.elim_inl, Sum.elim_inr]
      · rw [Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller, sub_self]; exact zero_mem _
      · rw [← CD.P.hσy l l' h]; exact hc _
      · obtain ⟨la, e1, e2⟩ := hE.2.1 (CD.P.μ i)
        have e3 := congrArg (WittVector.constantCoeff (p := p) (R := O)) (hue (CD.P.μ i))
        rw [map_mul, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller, ← e1] at e3
        have e4 : WittVector.constantCoeff (p := p) (R := O) (u (CD.P.μ i)) = la :=
          sub_eq_zero.1 (Vp.eq_zero _ ((mul_eq_zero.1 (show
          Vp.v (WittVector.constantCoeff (p := p) (R := O) (u (CD.P.μ i)) - la) *
            Vp.v (WittVector.constantCoeff (p := p) (R := O) (jz (CD.zc.C.coord (CD.P.μ i).1))) = 0 by
            rw [← map_mul, sub_mul, mul_comm, e3, sub_self, map_zero])).resolve_right
              fun h => hne _ (Vp.eq_zero _ h)))
        obtain ⟨xb, hxb⟩ := ChartCoordinates.exists_correspondModUniformizer CD.g_ne CD.hR CD.hb_ne CD.hRb (CD.P.lam i.1)
        have h1 := Ideal.Quotient.eq.1 (e2.symm.trans (hρ _ _ (CD.q_lam i.1 i.2 xb hxb)))
        rw [hsp] at h1
        have := add_mem h1 (lift_sub_mem_span_of_correspondModUniformizer CD hτ hxb (CD.P.hσlam l i h).symm)
        rwa [sub_add_sub_cancel, ← e4] at this
      · rw [Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller, sub_self]; exact zero_mem _
  have hX : ∀ k, j (CD.D.C.coord (coordIndex CD k)) = WittVector.teichmuller p (τ (CD.D.C.coord (coordIndex CD k))) := fun k => by
    rw [hjt, CD.P.σ.apply_symm_apply, Sum.elim_inl]
  have hLj : IsLift Vp CD.D.C j fun l => τ (CD.D.C.coord l) :=
    ⟨fun l hl => ⟨1, isUnit_one, by obtain ⟨k, rfl⟩ := exists_eq_of_mem_logCoords CD hl; rw [hX, mul_one]⟩, hT.1, hT.2⟩
  have hd := liftEquationIsDistinguished Vp _ _ CD.D.C j _ hLj
  have hF : WittVector.constantCoeff (p := p) (R := O) (j (CD.D.C.definingEquation p)) ∈ Ideal.span {boundaryMonomialAt CD.D.C τ} := by
    have := add_mem (hj (CD.D.C.definingEquation p)) (show τ (CD.D.C.definingEquation p) ∈ Ideal.span {boundaryMonomialAt CD.D.C τ} from
      Ideal.mem_span_singleton'.2 ⟨-τ CD.D.C.g, by simp [StrictLogChart.definingEquation, monomialValue_eq_apply, mul_comm]⟩)
    rwa [sub_add_cancel] at this
  refine ⟨j, hLj, hd, ⟨hT, fun l hl => ?_, fun s => mem_span_teichmuller_of_isDistinguished Vp hd hF (by
    rw [map_sub, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller]; exact hj s)⟩, fun s => Ideal.Quotient.eq.1 (RingHom.congr_fun
      (chartMapEqOfCongrTeichmuller Vp _ _ CD.zc.C _ ((Ideal.Quotient.mk _).comp (j.comp CD.P.Φ)) ((Ideal.Quotient.mk _).comp jz) hd
        (fun i => Ideal.Quotient.eq.2 ?_) ⟨_, hT.2, fun s => ?_⟩) s)⟩
  · obtain ⟨k, rfl⟩ := exists_eq_of_mem_logCoords CD hl
    rw [hX, sub_self, ((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hd).2.2.2.2.1 0).2 (zero_mem _)]; exact zero_le
  · show j (CD.P.Φ _) - jz _ ∈ _
    by_cases hi : i ∈ CD.P.J
    · obtain ⟨⟨k, hk⟩, hki⟩ := CD.P.μ.surjective ⟨i, hi⟩
      obtain rfl : (CD.P.μ ⟨k, hk⟩).1 = i := congrArg Subtype.val hki
      have e := congrArg CD.D.ι (zariskiCoord_mul_eq_coord CD k hk)
      rw [map_mul, toChartQuotient_zariskiCoord, CD.P.hσlam _ ⟨k, hk⟩ (CD.P.σ.apply_symm_apply _),
        CD.D.hX _ (CD.P.hσX _ k (CD.P.σ.apply_symm_apply _)).2, ← map_mul, Ideal.Quotient.eq] at e
      obtain ⟨c, hc'⟩ := Ideal.mem_span_singleton'.1 e
      have e2 := congrArg j hc'
      rw [map_mul, map_sub, map_mul, hX, ← hJ k hk, ← hue, hjt, CD.P.σ.apply_symm_apply] at e2
      obtain ⟨w, hw⟩ := (hu (CD.P.μ ⟨k, hk⟩)).exists_right_inv
      simp only [Sum.elim_inl, Sum.elim_inr] at e2
      exact Ideal.mem_span_singleton'.2 ⟨j c * w, by
        linear_combination w * e2 + (j (CD.P.Φ (CD.zc.C.coord (CD.P.μ ⟨k, hk⟩).1)) -
          jz (CD.zc.C.coord (CD.P.μ ⟨k, hk⟩).1)) * hw⟩
    · rw [CD.P.hσy _ ⟨i, hi⟩ (CD.P.σ.apply_symm_apply _), hjt, CD.P.σ.apply_symm_apply]
      simp
  · obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 (mem_span_teichmuller_of_isDistinguished Vp hd hF (x := j (CD.P.Φ s) - jz s) (by
      have := sub_mem (hj (CD.P.Φ s)) (hc s)
      rwa [sub_sub_sub_cancel_right, ← map_sub] at this))
    refine Ideal.mem_span_singleton'.2 ⟨Ideal.Quotient.mk _ a, ?_⟩
    simp only [RingHom.comp_apply]
    rw [← map_sub, ← hab, map_add, map_mul, (Ideal.Quotient.eq_zero_iff_mem (a := b * _)).2
      (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)), add_zero]
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.DictionaryWithoutBase.RestrictionToZariskiChart
