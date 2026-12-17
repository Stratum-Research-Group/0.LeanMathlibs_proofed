import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.AwayPullbackData
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.AwayPullback
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K'] {p : ℕ} [Fact p.Prime] {m : ℕ} {t : Fin m → Λ} {F₀ : InvertibleBoundaryVariety Λ K 0 p t} {l : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K'} {V : PointSpace Λ K'} {R : Subalgebra Λ K'} (D : GradedChartAtPoint p F₀ X' V R)
  {N : ℕ} {S₁ : Type u} [CommRing S₁] (G₀ : NaturalPolydiscAlgebra p D.B N S₁)
  {𝒢₁ : GradedModPowers S₁ (Ideal.span {(p : S₁), G₀.ι₁ D.c.C.monomial}) l} {g : S₁} {W : Type u} [CommRing W] {a : S₁ →+* W}
  {tA : D.c.A →+* W} {u0 : Fin D.c.n → W}

theorem mk_monomial_eq_toQuotient_prod : Ideal.Quotient.mk _ D.c.C.monomial = D.c.fch.ι (∏ i, D.c.xA i ^ D.c.C.α i) := by
  rw [StrictLogChart.monomial, map_prod, map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [map_pow, map_pow, D.c.hx]

theorem exists_chartLift_of_isAdicComplete (hN : 1 ≤ N) (H : AwayPullbackData D G₀ 𝒢₁ g a tA u0) (J : Ideal W) [IsAdicComplete J W]
    (hxJ : a (G₀.ι₁ D.c.C.monomial) ∈ J) (h0 : a G₀.FFn = 0) : ∃ tS : D.c.S →+* W, tS (D.c.C.definingEquation p) = 0 ∧
      (∀ (x : D.c.A) s, Ideal.Quotient.mk _ s = D.c.fch.ι x → tS s = tA x) ∧ tS D.c.C.monomial ∈ J ∧
      ∀ sB, tS (D.B.L.Φ sB) = a (G₀.ψ sB) := by
  have hπJ : tA (∏ i, D.c.xA i ^ D.c.C.α i) ∈ J := by
    refine Ideal.mem_of_dvd _ ?_ hxJ
    rw [StrictLogChart.monomial, map_prod, map_prod, map_prod]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
    rw [map_pow, map_pow, map_pow]
    by_cases hi : i ∈ D.c.C.xs
    · rw [H.tx i hi]; exact pow_dvd_pow_of_dvd (dvd_mul_right _ _) _
    · rw [D.c.C.α_zero i hi, pow_zero, pow_zero]
  obtain ⟨tS, htF, htS⟩ := exists_ringHom_definingEquation_eq_zero_extends D.c.fch J tA (by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]; exact hπJ)
  have htSx : tS D.c.C.monomial ∈ J := by rw [htS _ _ (mk_monomial_eq_toQuotient_prod D)]; exact hπJ
  have hπ : D.B.L.Φ D.cB.C.monomial = D.c.C.monomial * D.B.L.wπ := D.B.L.hπ
  refine ⟨tS, htF, htS, htSx, fun sB => DFunLike.congr_fun (f := tS.comp D.B.L.Φ) (g := a.comp G₀.ψ) ?_ sB⟩
  refine ringHom_ext_of_definingEquation_eq_zero D.cB.fch J _ _ ?_ ?_ ?_ ?_ fun b sB h => ?_
  · rw [RingHom.comp_apply, D.B.L.map_equation_eq_unit_mul, map_mul, htF, mul_zero]
  · obtain ⟨v, -, hv⟩ := G₀.exists_isUnit_baseMap_eq_mul
    rw [RingHom.comp_apply, hv, map_mul, h0, mul_zero]
  · rw [RingHom.comp_apply, hπ, map_mul]; exact J.mul_mem_right _ htSx
  · obtain ⟨c, hc⟩ := ZeroSection.monomial_dvd_baseMonomialPow (B := D.B) hN
    have h1 : Ideal.span (Set.range fun i => G₀.ι₁ (baseMonomialPow p D.B N) * G₀.bv i) ≤ J.comap a := Ideal.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      change a (G₀.ι₁ (baseMonomialPow p D.B N) * G₀.bv i) ∈ J
      rw [hc, map_mul, map_mul, map_mul]
      exact J.mul_mem_right _ (J.mul_mem_right _ hxJ))
    have h2 : a (G₀.ι₁ (D.B.L.Φ D.cB.C.monomial)) ∈ J := by rw [hπ, map_mul, map_mul]; exact J.mul_mem_right _ hxJ
    have := add_mem (Ideal.mem_comap.1 (h1 (G₀.hψΦ D.cB.C.monomial))) h2
    rwa [map_sub, sub_add_cancel] at this
  · obtain ⟨a', h1, h2⟩ := D.hΦ b sB h
    rw [RingHom.comp_apply, htS a' _ h2.symm, H.tB b sB a' h h1, RingHom.comp_apply]

theorem zeroSection_comp_chartLift_eq_mk [IsNoetherianRing Λ] (H : AwayPullbackData D G₀ 𝒢₁ g a tA u0) (eZ : W →+* D.c.S ⧸ Ideal.span {D.c.C.definingEquation p})
    (he : ∀ z, eZ (a z) = ZeroSection.zeroSectionModMonomial G₀ z) (tS : D.c.S →+* W) (htF : tS (D.c.C.definingEquation p) = 0)
    (htS : ∀ (x : D.c.A) s, Ideal.Quotient.mk _ s = D.c.fch.ι x → tS s = tA x) :
    (∀ s, eZ (tS s) = Ideal.Quotient.mk _ s) ∧ ∀ i ∈ D.c.C.xs, eZ (u0 i) = 1 := by
  have heA : ∀ x, eZ (tA x) = D.c.fch.ι x := eq_toQuotient_of_eq_on_base_and_var D (eZ.comp tA) (by
    rintro a' (⟨b, hb⟩ | ⟨b, hb⟩)
    · obtain ⟨sB, hs⟩ := Ideal.Quotient.mk_surjective (D.cB.fch.ι b)
      obtain ⟨a'', h1, h2⟩ := D.hΦ b sB hs
      rw [RingHom.comp_apply, H.tB b sB a' hs hb.symm, show a' = a'' from Subtype.ext (hb.symm.trans h1.symm), h2, he]
      exact ZeroSectionFraction.zeroSectionModMonomial_baseMap G₀ sB
    · obtain ⟨a'', h1, h2⟩ := D.hv b
      rw [RingHom.comp_apply, H.tv b a' hb.symm, show a' = a'' from Subtype.ext (hb.symm.trans h1.symm), h2, he]
      exact ZeroSection.zeroSectionModMonomial_chartMap G₀ _)
  have := FrobeniusIdealRefinement.isAdicComplete_quotient_definingEquation D.c.C
  refine ⟨DFunLike.congr_fun (f := eZ.comp tS) (g := Ideal.Quotient.mk _) ?_, fun i hi => ?_⟩
  · refine ringHom_ext_of_definingEquation_eq_zero D.c.fch (Ideal.span {Ideal.Quotient.mk (Ideal.span {D.c.C.definingEquation p}) D.c.C.monomial}) _ _
      (by rw [RingHom.comp_apply, htF, map_zero]) (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)) ?_
      (Ideal.mem_span_singleton_self _) fun x s h => by rw [RingHom.comp_apply, htS x s h, h, heA]
    rw [RingHom.comp_apply, htS _ _ (mk_monomial_eq_toQuotient_prod D), heA, ← mk_monomial_eq_toQuotient_prod D]
    exact Ideal.mem_span_singleton_self _
  · have := isDomain_chartRing_quotient_span_definingEquation D
    obtain ⟨w, z, h1, h2, h3⟩ := H.eu i hi
    have h5 := congrArg eZ h3
    rw [map_mul, he, he, h2] at h5
    exact mul_right_cancel₀ h1 (h5.trans (one_mul _).symm)

theorem exists_homogeneous_sub_mem_pow_of_chartLift (H : AwayPullbackData D G₀ 𝒢₁ g a tA u0) (J : Ideal W) (tS : D.c.S →+* W) (htF : tS (D.c.C.definingEquation p) = 0)
    (htS : ∀ (x : D.c.A) s, Ideal.Quotient.mk _ s = D.c.fch.ι x → tS s = tA x) (hx : tS D.c.C.monomial ∈ J) (d s)
    (hs : s ∈ D.𝒢.𝒜 d) (M : ℕ) : ∃ z ∈ 𝒢₁.𝒜 d, ∃ k : ℕ, tS s * a g ^ k - a z ∈ J ^ M := by
  obtain ⟨x, hx', y, hy⟩ := D.hσ.2 d s hs M
  obtain ⟨z, hz, k, hk⟩ := H.gr d x hx'
  obtain ⟨s', hs'⟩ := Ideal.Quotient.mk_surjective (D.c.fch.ι x)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 ((map_sub _ s s').trans (hs' ▸ hy)))
  have e : s = s' + D.c.C.monomial ^ M * y + c * D.c.C.definingEquation p := by linear_combination -hc
  refine ⟨z, hz, k, ?_⟩
  rw [e, map_add, map_add, map_mul, map_mul, htF, mul_zero, add_zero, htS x s' hs', add_mul, hk, add_sub_cancel_left, map_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hx M))

theorem exists_quotient_monomial_ringEquiv_away (hN : 1 ≤ N) (g : S₁) {O' : Type u} [CommRing O']
    (jj : Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g) →+* O')
    (hO : IsAdicCompletedAway (adicIdeal p G₀) (Ideal.Quotient.mk _ g) (jj.comp (algebraMap _ _))) :
    ∃ e : (O' ⧸ Ideal.span {((jj.comp (algebraMap (S₁ ⧸ Ideal.span {G₀.FFn}) _))
        (Ideal.Quotient.mk _ (G₀.ι₁ (∏ k, D.c.C.coord k ^ D.c.C.α k))))}) ≃+* Localization.Away (ZeroSection.toReducedPoly G₀ hN g),
      ∀ z, e (Ideal.Quotient.mk _ ((jj.comp (algebraMap (S₁ ⧸ Ideal.span {G₀.FFn}) _)) (Ideal.Quotient.mk _ z))) =
        algebraMap _ _ (ZeroSection.toReducedPoly G₀ hN z) := by
  rw [adicIdeal_eq_span_monomial] at hO
  obtain ⟨eq, heq⟩ := exists_quotient_span_equiv_of_isAdicCompletedAway jj hO
  exact ⟨eq.symm.trans (ZeroSection.modMonomialEquivAwayReduced G₀ hN g), fun z =>
    (congrArg (ZeroSection.modMonomialEquivAwayReduced G₀ hN g) (eq.symm_apply_eq.2 (heq _).symm)).trans (ZeroSection.modMonomialEquivAwayReduced_toModMonomial G₀ hN g z)⟩

theorem exists_naturalPolydiscChart [IsNoetherianRing Λ] (hN : 1 ≤ N) (hge : ZeroSection.zeroSectionModMonomial G₀ g = 1)
    {tA : D.c.A →+* Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g)} {u0}
    (H : AwayPullbackData D G₀ 𝒢₁ g ((algebraMap (S₁ ⧸ Ideal.span {G₀.FFn}) _).comp (Ideal.Quotient.mk _)) tA u0) :
    ∃ G : NaturalPolydiscChart p D.B N S₁, G.toNaturalPolydiscAlgebra = G₀ ∧ G.g = g ∧ G.h₀ = ZeroSection.toReducedPoly G₀ hN g ∧
      (∀ d s, s ∈ D.𝒢.𝒜 d → ∀ M : ℕ, ∃ z ∈ 𝒢₁.𝒜 d, ∃ k : ℕ,
        G.tS s * G.φ (Ideal.Quotient.mk _ G.g) ^ k - G.φ (Ideal.Quotient.mk _ z) ∈ (adicIdeal p G.toNaturalPolydiscAlgebra).map G.φ ^ M) ∧
      ∀ i ∈ D.c.C.xs, ∀ M : ℕ, ∃ z ∈ 𝒢₁.𝒜 0, ∃ k : ℕ,
        G.u i * G.φ (Ideal.Quotient.mk _ G.g) ^ k - G.φ (Ideal.Quotient.mk _ z) ∈ (adicIdeal p G.toNaturalPolydiscAlgebra).map G.φ ^ M := by
  have := G₀.noeth
  obtain ⟨O', _, jj, hO⟩ := exists_isAdicCompletedAway (adicIdeal p G₀) (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g)
  obtain ⟨em, hem⟩ := exists_quotient_monomial_ringEquiv_away D G₀ hN g jj hO
  have H' := H.map D G₀ jj
  rw [← RingHom.comp_assoc] at H'
  generalize jj.comp (algebraMap (S₁ ⧸ Ideal.span {G₀.FFn}) _) = φ at hO em hem H'
  have := hO.complete
  obtain ⟨tS, htF, htS, hx, hΦ⟩ := exists_chartLift_of_isAdicComplete D G₀ hN H' ((adicIdeal p G₀).map φ)
    (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    (by rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero])
  have := FrobeniusIdealRefinement.isAdicComplete_quotient_definingEquation D.c.C
  obtain ⟨eZ, heZ⟩ := hO.exists_comp_eq_of_isUnit (Ideal.span {Ideal.Quotient.mk (Ideal.span {D.c.C.definingEquation p}) D.c.C.monomial}) (ZeroSection.zeroSectionQuotient G₀)
    (by rw [ZeroSection.zeroSectionQuotient_mk, hge]; exact isUnit_one) (by
      rw [adicIdeal_eq_span_monomial, Ideal.map_span, Set.image_singleton, ZeroSection.zeroSectionQuotient_mk, ZeroSection.zeroSectionModMonomial_chartMap])
  have he : ∀ z, eZ (φ (Ideal.Quotient.mk _ z)) = ZeroSection.zeroSectionModMonomial G₀ z := fun z => DFunLike.congr_fun heZ _
  obtain ⟨het, heu⟩ := zeroSection_comp_chartLift_eq_mk D G₀ H' eZ he tS htF htS
  have h2 : ∀ i ∈ D.c.C.xs, ∀ M : ℕ, ∃ z ∈ 𝒢₁.𝒜 0, ∃ k : ℕ,
      jj (u0 i) * φ (Ideal.Quotient.mk _ g) ^ k - φ (Ideal.Quotient.mk _ z) ∈ (adicIdeal p G₀).map φ ^ M := fun i hi M => by
    obtain ⟨z, hz, k, hk⟩ := H'.gu i hi
    have h0 : jj (u0 i) * φ (Ideal.Quotient.mk _ g) ^ k - φ (Ideal.Quotient.mk _ z) = 0 := sub_eq_zero.2 hk
    exact ⟨z, hz, k, by rw [h0]; exact zero_mem _⟩
  refine ⟨⟨G₀, g, O', φ, hO, tS, htF, hΦ, fun b => ?_, _, fun i hi => ⟨H'.unit i hi, ?_⟩, eZ,
    fun s => (he _).trans (ZeroSection.zeroSectionModMonomial_chartMap G₀ s), fun i => (he _).trans (ZeroSection.zeroSectionModMonomial_polydiscVar G₀ i), het, heu,
    ZeroSection.toReducedPoly G₀ hN g, ZeroSection.constantCoeff_toReducedPoly_eq_one G₀ hN g hge, em, fun s => (hem _).trans (by rw [ZeroSection.toReducedPoly_chartMap]),
    fun i => (hem _).trans (by rw [ZeroSection.φ_polydiscVar])⟩, rfl, rfl, rfl, exists_homogeneous_sub_mem_pow_of_chartLift D G₀ H' _ tS htF htS hx, h2⟩
  · obtain ⟨a', h1, h2⟩ := D.hv b
    exact (htS a' _ h2.symm).trans (H'.tv b a' h1)
  · exact (htS _ _ (D.c.hx i).symm).trans (H'.tx i hi)

theorem exists_naturalChartAtPoint [IsNoetherianRing Λ] (𝒢₁ : GradedModPowers S₁ (Ideal.span {(p : S₁), G₀.ι₁ D.c.C.monomial}) l)
    [IsDomain (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) 1))]
    (T : K' →+* FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) 1)))
    (hN : 1 ≤ N) (H : PullbackRegularity D G₀ T) (hv : ∀ a, D.B.v a ∈ D.𝒢.𝒜 (Pi.single a 1))
    (hι : ∀ l' s, s ∈ D.𝒢.𝒜 l' → G₀.ι₁ s ∈ 𝒢₁.𝒜 l') (hb : ∀ i, G₀.bv i ∈ 𝒢₁.𝒜 0) (hψ : ∀ sB, G₀.ψ sB ∈ 𝒢₁.𝒜 0)
    (hFF : G₀.FFn ∈ 𝒢₁.𝒜 0) : ∃ D' : NaturalChartAtPoint p F₀ N X' V R, D'.toGradedChartAtPoint = D.toGradedChartAtPoint ∧
      ∀ d, ∃ s ∈ D'.𝒢.𝒜 0, D'.G.h₀.coeff d = Ideal.Quotient.mk _ s := by
  obtain ⟨g, hg0, hge, tA, u0, H'⟩ := exists_awayPullbackData D G₀ 𝒢₁ T H hv hι hb hψ hFF
  obtain ⟨G, rfl, rfl, h0, h1, h2⟩ := exists_naturalPolydiscChart D G₀ hN hge H'
  refine ⟨{ toGradedChartAtPoint := D.toGradedChartAtPoint, S₁ := S₁, G := G, 𝒢₁ := 𝒢₁, hι₁ := hι, hb0 := hb, hψ0 := hψ, hFFn0 := hFF,
            hg0 := hg0, htS := h1, hu0 := h2 }, rfl, fun d => ?_⟩
  change ∃ s ∈ D.𝒢.𝒜 0, G.h₀.coeff d = _
  rw [h0]; exact ZeroSection.exists_toReducedPoly_coeff_eq_mk_of_mem_zero D.𝒢 G.toNaturalPolydiscAlgebra 𝒢₁ hN hι hb hg0 d
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.AwayPullback
