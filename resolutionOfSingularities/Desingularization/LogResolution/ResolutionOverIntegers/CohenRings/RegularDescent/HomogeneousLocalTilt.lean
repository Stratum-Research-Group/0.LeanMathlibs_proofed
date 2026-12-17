import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.GradedMonomialQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.AwayQuotientCoaction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.HomogeneousAwayGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LocalizationAtPrimeEquality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.MonomialQuotientEquiv
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.HomogeneousLogChartExistence
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HomogeneousLocalTilt
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LocalTiltPresentation Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WeightGradingCoaction MvPolynomial AddMonoidAlgebra Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension

theorem exists_awayQuotSpan_mul_ringHom {A : Type u} [CommRing A] (h a y : A) : ∃ CE : AwayQuotSpan h y →+* AwayQuotSpan (h * a) y,
    (∀ b, CE (Ideal.Quotient.mk _ (algebraMap A _ b)) = Ideal.Quotient.mk _ (algebraMap A _ b)) ∧
    ∀ c, CE c = 0 → ∃ m : ℕ, Ideal.Quotient.mk _ (algebraMap A _ a) ^ m * c = 0 := by
  obtain ⟨CE, hCE⟩ : ∃ CE : AwayQuotSpan h y →+* AwayQuotSpan (h * a) y,
      ∀ b, CE (Ideal.Quotient.mk _ (algebraMap A _ b)) = Ideal.Quotient.mk _ (algebraMap A _ b) := by
    refine ⟨Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (IsLocalization.Away.awayToAwayRight
      (S := Localization.Away h) (P := Localization.Away (h * a)) h a)) ?_, fun b => ?_⟩
    · intro c0 hc0
      obtain ⟨c1, rfl⟩ := Ideal.mem_span_singleton'.mp hc0
      rw [RingHom.comp_apply, map_mul, IsLocalization.Away.awayToAwayRight_eq, map_mul,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), mul_zero]
    · rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, IsLocalization.Away.awayToAwayRight_eq]
  refine ⟨CE, hCE, fun c hc => ?_⟩
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨⟨b, t⟩, hb⟩ := IsLocalization.surj (Submonoid.powers h) c
  have h1 : algebraMap A (Localization.Away (h * a)) b ∈ (Ideal.span {y}).map (algebraMap A _) := by
    rw [Ideal.map_span, Set.image_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← hCE, ← hb, map_mul, map_mul, hc, zero_mul]
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers (h * a)) _ _ _).1 h1 |>
    fun ⟨v, hv, hv2⟩ => (⟨⟨v, hv⟩, hv2⟩ : ∃ v : Submonoid.powers (h * a), v.1 * b ∈ Ideal.span {y})
  refine ⟨m, ?_⟩
  have h2 := Ideal.Quotient.eq_zero_iff_mem.2 (show algebraMap A (Localization.Away h) ((h * a) ^ m * b) ∈
    Ideal.span {algebraMap A (Localization.Away h) y} by
      rw [← Set.image_singleton, ← Ideal.map_span]; exact Ideal.mem_map_of_mem _ hm)
  have hu := ((IsLocalization.map_units (Localization.Away h) t).mul
    ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away h) h).pow m)).map
      (Ideal.Quotient.mk (Ideal.span {algebraMap A (Localization.Away h) y}))
  refine hu.mul_right_eq_zero.1 ?_
  rw [← h2, map_mul (algebraMap A _), ← hb]
  simp only [map_mul, map_pow, mul_pow]; ring

set_option maxHeartbeats 1600000 in
theorem homogeneousLocalTiltExists (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : HomogeneousChartData.HomogeneousPBasis.HomogeneousLocalTiltExists Λ := by
  intro p _ κ _ _ red e m s t φ hW A _ _ _ _ j 𝒜 _ q _ _ R0 _ _ _ r x α dx hx hα hm hspan hdim
  classical
  haveI := hW.noeth
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing Λ A
  haveI : IsNoetherianRing R0 := IsLocalization.isNoetherianRing q.primeCompl R0 ‹_›
  haveI : IsLocalRing R0 := IsLocalization.AtPrime.isLocalRing R0 q
  have hmax : spanRange (fun i => algebraMap A R0 (x i)) = maximalIdeal R0 :=
    SetLike.coe_injective (hspan.trans (by ext y; exact (mem_maximalIdeal y).symm))
  haveI := isRegularLocalRing_of_spanRange_eq_maximalIdeal _ hmax hdim
  have hy : CompletedCoordinateChart.monomial x α ∈ 𝒜 (∑ i, α i • dx i) := SetLike.prod_pow_mem_graded 𝒜 dx x α fun i _ => hx i
  set y := CompletedCoordinateChart.monomial x α with hyd
  have hyR : algebraMap A R0 y = ∏ i, algebraMap A R0 (x i) ^ α i := by
    rw [hyd, CompletedCoordinateChart.monomial, map_prod]; simp only [map_pow]
  obtain ⟨h1, d1, hh1, hq1, a1, a2, CM, hCM, hred, N, gA, wA, hg, hgen⟩ := HomogeneousColonIdeal.exists_homogeneous_away_adjoin_eq_top hW 𝒜 q R0 y _ hy hm
  have hle : Ideal.span {algebraMap A R0 y} ≤ maximalIdeal R0 := by
    obtain ⟨i, hi⟩ := hα
    rw [Ideal.span_le, Set.singleton_subset_iff, hyR]
    obtain ⟨c, hc⟩ := (dvd_pow_self (algebraMap A R0 (x i)) hi).trans
      (Finset.dvd_prod_of_mem (fun i => algebraMap A R0 (x i) ^ α i) (Finset.mem_univ i))
    rw [SetLike.mem_coe, hc, ← hmax]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  letI := isLocalRing_quotient_of_le_maximalIdeal _ hle
  have hun : ∀ v ∉ q, IsUnit (CM (Ideal.Quotient.mk _ (algebraMap A _ v))) := fun v hv => by
    rw [hCM]; exact (IsLocalization.map_units R0 (⟨v, hv⟩ : q.primeCompl)).map _
  let c : A →+* AwayQuotSpan h1 y := (Ideal.Quotient.mk _).comp (algebraMap A _)
  let ψ : MvPolynomial (Fin r ⊕ Option (Fin N)) κ →ₐ[κ] AwayQuotSpan h1 y := aeval (Sum.elim (fun i => c (x i))
    fun o => o.elim (Ideal.Quotient.mk _ (IsLocalization.Away.invSelf h1)) fun i => c (gA i))
  let w : Fin r ⊕ Option (Fin N) → Fin j → ℤ := Sum.elim dx fun o => o.elim (-d1) wA
  have hψ : Function.Surjective ψ := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← hgen, Algebra.adjoin_le_iff]
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨X (Sum.inr none), aeval_X _ _⟩, ⟨X (Sum.inr (some i)), aeval_X _ _⟩]
  have he : (mapCoeffRingHom ψ.toRingHom).comp (weightCoaction w) = (awayQuotientCoaction 𝒜 h1 d1 hh1 y _ hy).comp ψ.toRingHom := by
    refine mapCoeffRingHom_comp_weightCoaction_of_C_of_X w _ _ (fun a => ?_) ?_
    · obtain ⟨a, rfl⟩ := hW.red_surj a
      have : ψ.toRingHom (C (red a)) = c (algebraMap Λ A a) := (ψ.commutes _).trans (hred a)
      rw [this]; exact awayQuotientCoaction_mk_of_mem 𝒜 _ _ _ _ _ _ (HomogeneousColonIdeal.algebraMap_mem_zero 𝒜 a)
    · rintro (i | _ | i) <;> simp only [ψ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
      exacts [awayQuotientCoaction_mk_of_mem 𝒜 _ _ _ _ _ _ (hx i), awayQuotientCoaction_invSelf 𝒜 _ _ _ _ _ _, awayQuotientCoaction_mk_of_mem 𝒜 _ _ _ _ _ _ (hg i)]
  have hψX : ∀ i, ψ (X (Sum.inl i)) = c (x i) := fun i => aeval_X _ _
  obtain ⟨k, f, s', ls, hf, hf0, hs, hsu, h3, h4⟩ := exists_isWeightedHomogeneous_ker_generators w _ ψ hψ he _ hmax hdim α hα _ hyR CM
    (fun m => by
      obtain ⟨r0, rfl⟩ := Ideal.Quotient.mk_surjective m
      obtain ⟨⟨b, v⟩, hbv⟩ := IsLocalization.surj q.primeCompl r0
      exact ⟨c b, c v.1, hun _ v.2, by
        show _ * CM (Ideal.Quotient.mk _ _) = CM (Ideal.Quotient.mk _ _)
        rw [hCM, hCM, ← map_mul, hbv]⟩)
    (fun c0 hc0 => by
      obtain ⟨v, hv, h0⟩ := exists_not_mem_mul_eq_zero_of_quotient_map_eq_zero q h1 y _ rfl CM.toRingHom hCM c0 hc0
      exact ⟨_, hun v hv, h0⟩)
    Sum.inl Sum.inl_injective (fun i => by rw [hψX]; exact hCM _)
  obtain ⟨n, a', ha', hrel⟩ := exists_mem_mul_pow_eq_of_awayQuotientCoaction_eq 𝒜 h1 d1 hh1 y _ hy (apply_map_eq_single_of_isWeightedHomogeneous he hs)
  replace hrel : ψ s' * c h1 ^ n = c a' := by rw [← map_pow]; exact hrel
  have ha'q : a' ∉ q := fun h => by
    have hu : IsUnit (CM (c a')) := by rw [← hrel, map_mul, map_pow]; exact hsu.mul ((hun h1 hq1).pow n)
    rw [show CM (c a') = _ from hCM a'] at hu
    exact (mem_maximalIdeal _).mp (mk_mem_maximalIdeal_quotient _ hle ((IsLocalization.AtPrime.to_map_mem_maximal_iff R0 q a').mpr h)) hu
  have hh := SetLike.mul_mem_graded hh1 ha'
  refine ⟨h1 * a', _, hh, fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hq1 ha'q, ?_⟩
  obtain ⟨CE, hCE, hCk⟩ := exists_awayQuotSpan_mul_ringHom h1 a' y
  have heE : (mapCoeffRingHom (CE.comp ψ.toRingHom)).comp (weightCoaction w) =
      (awayQuotientCoaction 𝒜 (h1 * a') _ hh y _ hy).comp (CE.comp ψ.toRingHom) := by
    rw [← RingHom.comp_assoc, awayQuotientCoaction_comp_eq_of_algebraMap 𝒜 h1 d1 hh1 y _ hy _ _ hh CE hCE, RingHom.comp_assoc, ← he]
    exact RingHom.ext fun G => (mapCoeffRingHom_mapCoeffRingHom _ _ _).symm
  have hcu : IsUnit (c h1) := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away h1) h1).map
    (Ideal.Quotient.mk (Ideal.span {algebraMap A (Localization.Away h1) y}))
  have haU : IsUnit (CE (c a')) := by
    rw [show CE (c a') = _ from hCE a']
    exact (IsLocalization.Away.isUnit_of_dvd (S := Localization.Away (h1 * a')) (h1 * a') (dvd_mul_left a' h1)).map _
  have hrelE : CE (ψ s') * CE (c h1) ^ n = CE (c a') := by rw [← map_pow, ← map_mul, hrel]
  obtain ⟨Rb, i1, i2, i3, ℬ, i4, Xb, eb, g1, g2, g3, g4, g5⟩ := exists_gradedAlgebra_quotient_monomial_equiv w _ (CE.comp ψ.toRingHom) heE α Sum.inl f s' ls hf hs
    (fun j => by show CE (ψ _) = 0; rw [hf0, map_zero])
    (by
      show CE (ψ _) = 0
      have : ψ (∏ i, X (Sum.inl i) ^ α i) = c y := by
        show _ = c (∏ i, x i ^ α i)
        rw [map_prod, map_prod]; simp only [map_pow, hψX]
      rw [this, show c y = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero])
    (isUnit_of_mul_isUnit_left (hrelE ▸ haU))
    (fun E' => by
      obtain ⟨e', rfl⟩ := Ideal.Quotient.mk_surjective E'
      obtain ⟨⟨b, _, m, rfl⟩, hbt⟩ := IsLocalization.surj (Submonoid.powers (h1 * a')) e'
      obtain ⟨u0, hu0⟩ := hcu.exists_right_inv
      obtain ⟨G, hG⟩ := hψ (c b * u0 ^ ((n + 1) * m))
      refine ⟨G, m, ?_⟩
      have e2 := congrArg (Ideal.Quotient.mk (Ideal.span {algebraMap A (Localization.Away (h1 * a')) y})) hbt
      simp only [map_mul, map_pow] at e2
      rw [← hCE h1, ← hCE a', ← hCE b] at e2
      show CE (ψ G) = _ * CE (ψ s') ^ m
      rw [hG, map_mul, map_pow]
      exact mul_pow_mul_eq_of_mul_eq_one _ _ (CE (c h1)) _ _ m n (by rw [← map_mul, hu0, map_one]) (by rw [hrelE]; exact e2))
    (fun G hG => by
      obtain ⟨m, hm⟩ := hCk _ hG
      refine ⟨m + 1, ?_⟩
      rw [pow_succ', mul_assoc]
      refine h3 _ (((hcu.pow n).pow m).mul_right_eq_zero.1 ?_)
      rw [map_mul, map_pow, ← mul_assoc, ← mul_pow, mul_comm (c h1 ^ n), hrel]; exact hm) h4
  refine ⟨Rb, i1, i2, i3, ℬ, i4, Xb, eb, g1, g2, fun i => (g3 i).trans ?_, fun l a ha => ?_,
    fun l b hb => exists_mem_mul_pow_eq_of_awayQuotientCoaction_eq 𝒜 _ _ hh y _ hy (g5 l b hb)⟩
  · show CE (ψ _) = _
    rw [hψX]; exact hCE _
  · obtain ⟨G, hG⟩ := hψ (c a)
    obtain ⟨b, hb, hb2⟩ := g4 _ l (weightedHomogeneousComponent_isWeightedHomogeneous l G)
    refine ⟨b, hb, hb2.trans ?_⟩
    show CE (ψ.toRingHom _) = _
    rw [map_weightedHomogeneousComponent_eq_coeff he, show ψ.toRingHom G = c a from hG,
      show awayQuotientCoaction 𝒜 h1 d1 hh1 y _ hy (c a) = _ from awayQuotientCoaction_mk_of_mem 𝒜 _ _ _ _ _ _ ha]
    simpa using hCE a
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HomogeneousLocalTilt
