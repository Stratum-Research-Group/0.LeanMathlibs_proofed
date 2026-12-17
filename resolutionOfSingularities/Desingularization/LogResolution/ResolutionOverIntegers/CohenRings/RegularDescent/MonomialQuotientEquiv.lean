import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.SMulRegularLocalizationAway
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace LocalTiltPresentation

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient MvPolynomial

universe u

theorem mul_pow_mul_eq_of_mul_eq_one {R : Type*} [CommRing R] (e'' S U V B : R) (m e : ℕ) (hUV : U * V = 1)
    (h1 : e'' * (U * (S * U ^ e)) ^ m = B) : B * V ^ ((e + 1) * m) = e'' * S ^ m := by
  rw [← h1]
  have : (U * (S * U ^ e)) ^ m * V ^ ((e + 1) * m) = S ^ m * ((U * V) ^ (e + 1)) ^ m := by ring
  rw [mul_assoc, this, hUV, one_pow, one_pow, mul_one]

theorem exists_finiteType_isSMulRegular_monomial_quotient_equiv {κ : Type u} [Field κ] {A : Type u} [CommRing A] [IsDomain A] (q : Ideal A) [q.IsPrime]
    {R0 : Type u} [CommRing R0] [Algebra A R0] [IsLocalization.AtPrime R0 q] [IsRegularLocalRing R0]
    {r : ℕ} (x : Fin r → A) (α : Fin r → ℕ) {n : ℕ} (hn : 0 < n) (ι : Fin n → Fin r)
    (hι : Function.Injective ι) (hια : ∀ j, 1 ≤ α (ι j)) (hsupp : ∀ i, α i ≠ 0 → ∃ j, ι j = i)
    (hx : IsPartRegularSystemOfParameters (fun j => algebraMap A R0 (x (ι j)))) (h0 : A) (hh0 : h0 ∉ q)
    [Algebra κ (Localization.Away h0 ⧸ Ideal.span {algebraMap A (Localization.Away h0) (CompletedCoordinateChart.monomial x α)})]
    [Algebra.FiniteType κ (Localization.Away h0 ⧸ Ideal.span {algebraMap A (Localization.Away h0) (CompletedCoordinateChart.monomial x α)})]
    [Algebra κ (R0 ⧸ Ideal.span {∏ j, algebraMap A R0 (x (ι j)) ^ α (ι j)})]
    (CM : (Localization.Away h0 ⧸ Ideal.span {algebraMap A (Localization.Away h0) (CompletedCoordinateChart.monomial x α)}) →ₐ[κ]
      (R0 ⧸ Ideal.span {∏ j, algebraMap A R0 (x (ι j)) ^ α (ι j)}))
    (hCM : ∀ b, CM (Ideal.Quotient.mk _ (algebraMap A _ b)) = Ideal.Quotient.mk _ (algebraMap A R0 b)) :
    ∃ h : A, h ∉ q ∧ ∃ (Rb : Type u) (_ : CommRing Rb) (_ : Algebra κ Rb) (_ : Algebra.FiniteType κ Rb)
      (X : Fin r → Rb) (eb : Rb ⧸ Ideal.span {CompletedCoordinateChart.monomial X α} ≃+*
        Localization.Away h ⧸ Ideal.span {algebraMap A (Localization.Away h) (CompletedCoordinateChart.monomial x α)}),
      IsSMulRegular Rb (CompletedCoordinateChart.monomial X α) ∧
        ∀ i, eb (Ideal.Quotient.mk _ (X i)) = Ideal.Quotient.mk _ (algebraMap A (Localization.Away h) (x i)) := by
  classical
  have hyA : CompletedCoordinateChart.monomial x α = ∏ j, x (ι j) ^ α (ι j) := prod_pow_eq_prod_pow_comp_of_injective x α ι hι hsupp
  have hyR : algebraMap A R0 (CompletedCoordinateChart.monomial x α) = ∏ j, algebraMap A R0 (x (ι j)) ^ α (ι j) := by
    rw [hyA, map_prod]; simp only [map_pow]
  have hyRle : Ideal.span {∏ j, algebraMap A R0 (x (ι j)) ^ α (ι j)} ≤ maximalIdeal R0 := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    have i0 : Fin n := ⟨0, hn⟩
    obtain ⟨c, hc⟩ := dvd_trans (dvd_pow_self (algebraMap A R0 (x (ι i0))) (by have := hια i0; omega))
      (Finset.dvd_prod_of_mem (fun j => algebraMap A R0 (x (ι j)) ^ α (ι j)) (Finset.mem_univ i0))
    rw [SetLike.mem_coe, hc]; exact Ideal.mul_mem_right _ _ (hx.1 i0)
  letI : IsLocalRing (R0 ⧸ Ideal.span {∏ j, algebraMap A R0 (x (ι j)) ^ α (ι j)}) := isLocalRing_quotient_of_le_maximalIdeal _ hyRle
  have hunitM : ∀ v ∉ q, IsUnit (Ideal.Quotient.mk (Ideal.span {∏ j, algebraMap A R0 (x (ι j)) ^ α (ι j)})
      (algebraMap A R0 v)) :=
    fun v hv => (IsLocalization.map_units R0 (⟨v, hv⟩ : q.primeCompl)).map _
  obtain ⟨N, ψ, k, g, s, hψs, hψX, hsU, hg, h1, h2⟩ := exists_mvPolynomial_presentation_ker_sup_prod_pow (κ := κ) hn
    (fun j => algebraMap A R0 (x (ι j))) (fun j => α (ι j)) hx hια CM
    (fun j => Ideal.Quotient.mk _ (algebraMap A _ (x (ι j)))) (fun j => hCM _) (fun m => by
      obtain ⟨r0, rfl⟩ := Ideal.Quotient.mk_surjective m
      obtain ⟨⟨b, v⟩, hbv⟩ := IsLocalization.mk'_surjective q.primeCompl r0
      simp only at hbv
      subst hbv
      refine ⟨Ideal.Quotient.mk _ (algebraMap A _ b), Ideal.Quotient.mk _ (algebraMap A _ v.1), ?_, ?_⟩
      · rw [hCM]; exact hunitM v.1 v.2
      · rw [hCM, hCM, ← map_mul, IsLocalization.mk'_spec])
  choose c hcq hc using fun j => exists_not_mem_mul_eq_zero_of_quotient_map_eq_zero q h0 (CompletedCoordinateChart.monomial x α) _ hyR CM.toRingHom hCM (ψ (g j)) (hg j)
  choose t ht using fun j => hψs (Ideal.Quotient.mk (Ideal.span {algebraMap A (Localization.Away h0) (CompletedCoordinateChart.monomial x α)})
    (algebraMap A (Localization.Away h0) (c j)))
  set s' := s * ∏ j, t j with hs'
  have hCt : ∀ j, IsUnit (CM (ψ (t j))) := fun j => by rw [ht j, hCM]; exact hunitM _ (hcq j)
  have hs'U : IsUnit (CM (ψ s')) := by
    rw [hs', map_mul, map_mul, map_prod, map_prod]
    exact hsU.mul (Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one fun j _ => hCt j)
  obtain ⟨c', hc'⟩ := Ideal.Quotient.mk_surjective (ψ s')
  obtain ⟨⟨a', t0⟩, hae⟩ := IsLocalization.mk'_surjective (Submonoid.powers h0) c'
  simp only at hae
  obtain ⟨e, he⟩ := (Submonoid.mem_powers_iff _ _).mp t0.2
  have hrel : ψ s' * Ideal.Quotient.mk (Ideal.span {algebraMap A (Localization.Away h0) (CompletedCoordinateChart.monomial x α)})
      (algebraMap A (Localization.Away h0) h0) ^ e =
      Ideal.Quotient.mk _ (algebraMap A (Localization.Away h0) a') := by
    rw [← hc', ← hae, ← map_pow, ← map_mul, ← map_pow, he, IsLocalization.mk'_spec]
  have ha'q : a' ∉ q := by
    intro ha'
    have hu : IsUnit (CM (Ideal.Quotient.mk _ (algebraMap A (Localization.Away h0) a'))) := by
      rw [← hrel, map_mul, map_pow, hCM]; exact hs'U.mul ((hunitM h0 hh0).pow e)
    rw [hCM] at hu
    have hm : algebraMap A R0 a' ∈ maximalIdeal R0 :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff R0 q a').mpr ha'
    exact (mem_maximalIdeal _).mp (mk_mem_maximalIdeal_quotient _ hyRle hm) hu
  have hhq : h0 * a' ∉ q := fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hh0 ha'q
  refine ⟨h0 * a', hhq, ?_⟩
  obtain ⟨CE, hCE⟩ : ∃ CE : (Localization.Away h0 ⧸ Ideal.span {algebraMap A (Localization.Away h0) (CompletedCoordinateChart.monomial x α)}) →+*
      (Localization.Away (h0 * a') ⧸ Ideal.span {algebraMap A (Localization.Away (h0 * a')) (CompletedCoordinateChart.monomial x α)}),
      ∀ b, CE (Ideal.Quotient.mk _ (algebraMap A _ b)) = Ideal.Quotient.mk _ (algebraMap A _ b) := by
    refine ⟨Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (IsLocalization.Away.awayToAwayRight
      (S := Localization.Away h0) (P := Localization.Away (h0 * a')) h0 a')) ?_, fun b => ?_⟩
    · intro c0 hc0
      obtain ⟨c1, rfl⟩ := Ideal.mem_span_singleton'.mp hc0
      rw [RingHom.comp_apply, map_mul, IsLocalization.Away.awayToAwayRight_eq, map_mul,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), mul_zero]
    · rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, IsLocalization.Away.awayToAwayRight_eq]
  have hhU : IsUnit (algebraMap A R0 (h0 * a')) := IsLocalization.map_units R0 (⟨h0 * a', hhq⟩ : q.primeCompl)
  obtain ⟨EM, hEM⟩ : ∃ EM : (Localization.Away (h0 * a') ⧸
      Ideal.span {algebraMap A (Localization.Away (h0 * a')) (CompletedCoordinateChart.monomial x α)}) →+*
      (R0 ⧸ Ideal.span {∏ j, algebraMap A R0 (x (ι j)) ^ α (ι j)}),
      ∀ b, EM (Ideal.Quotient.mk _ (algebraMap A _ b)) = Ideal.Quotient.mk _ (algebraMap A R0 b) := by
    refine ⟨Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp
      (IsLocalization.Away.lift (S := Localization.Away (h0 * a')) (h0 * a') hhU)) ?_, fun b => ?_⟩
    · intro c0 hc0
      obtain ⟨c1, rfl⟩ := Ideal.mem_span_singleton'.mp hc0
      rw [RingHom.comp_apply, map_mul, IsLocalization.Away.lift_eq, map_mul, hyR,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), mul_zero]
    · rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, IsLocalization.Away.lift_eq]
  have hEMCE : ∀ c0, EM (CE c0) = CM c0 := by
    have : EM.comp CE = CM.toRingHom := by
      apply Ideal.Quotient.ringHom_ext
      apply IsLocalization.ringHom_ext (Submonoid.powers h0)
      ext b
      simp only [RingHom.comp_apply, hCE, hEM]
      exact (hCM b).symm
    intro c0; exact DFunLike.congr_fun this c0
  set Θ0 : MvPolynomial (Fin n ⊕ Fin N) κ →+* _ := CE.comp ψ.toRingHom with hΘ0
  have hΘ0a : ∀ G, Θ0 G = CE (ψ G) := fun G => rfl
  have hU : IsUnit (CE (Ideal.Quotient.mk _ (algebraMap A (Localization.Away h0) h0))) := by
    rw [hCE]
    exact (IsLocalization.Away.isUnit_of_dvd (S := Localization.Away (h0 * a')) (h0 * a') (dvd_mul_right h0 a')).map _
  have ha''U : IsUnit (CE (Ideal.Quotient.mk _ (algebraMap A (Localization.Away h0) a'))) := by
    rw [hCE]
    exact (IsLocalization.Away.isUnit_of_dvd (S := Localization.Away (h0 * a')) (h0 * a') (dvd_mul_left a' h0)).map _
  have hrelE : Θ0 s' * CE (Ideal.Quotient.mk _ (algebraMap A (Localization.Away h0) h0)) ^ e =
      CE (Ideal.Quotient.mk _ (algebraMap A (Localization.Away h0) a')) := by
    rw [hΘ0a, ← map_pow, ← map_mul, hrel]
  have hΘs : IsUnit (Θ0 s') := isUnit_of_mul_isUnit_left (hrelE ▸ ha''U)
  have hΘg : ∀ j, Θ0 (g j) = 0 := by
    intro j
    have hdvd : t j ∣ s' := by
      rw [hs']; exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) s
    have htU : IsUnit (Θ0 (t j)) := isUnit_of_dvd_unit (map_dvd Θ0 hdvd) hΘs
    have h0' : Θ0 (t j) * Θ0 (g j) = 0 := by
      rw [hΘ0a, hΘ0a, ← map_mul, ht j, hc j, map_zero]
    exact htU.mul_right_eq_zero.mp h0'
  have e1 : Ideal.Quotient.mk (Ideal.span {algebraMap A (Localization.Away h0) (CompletedCoordinateChart.monomial x α)})
      (algebraMap A (Localization.Away h0) (CompletedCoordinateChart.monomial x α)) =
      ∏ j, (Ideal.Quotient.mk (Ideal.span {algebraMap A (Localization.Away h0) (CompletedCoordinateChart.monomial x α)})
        (algebraMap A (Localization.Away h0) (x (ι j)))) ^ α (ι j) := by
    rw [hyA, map_prod, map_prod]; simp only [map_pow]
  have hΘw : Θ0 (∏ j, X (Sum.inl j) ^ α (ι j)) = 0 := by
    rw [hΘ0a, map_prod]
    simp only [map_pow, hψX]
    rw [← e1, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero]
  have hsurjΘ : ∀ E', ∃ (G : MvPolynomial (Fin n ⊕ Fin N) κ) (m : ℕ), Θ0 G = E' * Θ0 s' ^ m := by
    intro E'
    obtain ⟨e', rfl⟩ := Ideal.Quotient.mk_surjective E'
    obtain ⟨⟨b, t1⟩, hbt⟩ := IsLocalization.surj (Submonoid.powers (h0 * a')) e'
    obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).mp t1.2
    simp only at hbt
    obtain ⟨u0, hu0⟩ := ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away h0) h0).map
      (Ideal.Quotient.mk (Ideal.span {algebraMap A (Localization.Away h0) (CompletedCoordinateChart.monomial x α)}))).exists_right_inv
    obtain ⟨G, hG⟩ := hψs (Ideal.Quotient.mk _ (algebraMap A (Localization.Away h0) b) * u0 ^ ((e + 1) * m))
    refine ⟨G, m, ?_⟩
    have e2 := congrArg (Ideal.Quotient.mk (Ideal.span {algebraMap A (Localization.Away (h0 * a')) (CompletedCoordinateChart.monomial x α)})) hbt
    rw [← hm] at e2
    simp only [map_mul, map_pow] at e2
    rw [← hCE h0, ← hCE a', ← hrelE, ← hCE b] at e2
    rw [hΘ0a, hG, map_mul, map_pow]
    exact mul_pow_mul_eq_of_mul_eq_one _ _ _ _ _ m e (by rw [← map_mul, hu0, map_one]) e2
  have hkerΘ : ∀ G, Θ0 G = 0 → ∃ m : ℕ, s' ^ m * G ∈ spanRange g ⊔ Ideal.span {∏ j, X (Sum.inl j) ^ α (ι j)} := by
    intro G hG
    refine ⟨1, ?_⟩
    have hCMG : CM (ψ G) = 0 := by
      have : CE (ψ G) = 0 := hG
      rw [← hEMCE, this, map_zero]
    have := h1 G hCMG
    rw [pow_one, hs', mul_comm s, mul_assoc]; exact Ideal.mul_mem_left _ _ this
  obtain ⟨eb0, heb0⟩ := exists_ringEquiv_localizationAway_quotient_of_ker g (∏ j, X (Sum.inl j) ^ α (ι j)) s' Θ0 hΘg hΘw hΘs hsurjΘ hkerΘ
  have hGx : ∀ i, ∃ G : MvPolynomial (Fin n ⊕ Fin N) κ,
      ψ G = Ideal.Quotient.mk _ (algebraMap A (Localization.Away h0) (x i)) ∧ ∀ j, ι j = i → G = X (Sum.inl j) := by
    intro i
    by_cases hi : ∃ j, ι j = i
    · obtain ⟨j, rfl⟩ := hi
      exact ⟨X (Sum.inl j), hψX j, fun j' hj' => by rw [hι hj']⟩
    · obtain ⟨G, hG⟩ := hψs (Ideal.Quotient.mk _ (algebraMap A (Localization.Away h0) (x i)))
      exact ⟨G, hG, fun j hj => (hi ⟨j, hj⟩).elim⟩
  choose Gx hGxψ hGxι using hGx
  have hGxι' : ∀ j, Gx (ι j) = X (Sum.inl j) := fun j => hGxι _ j rfl
  set Xb : Fin r → Localization.Away (Ideal.Quotient.mk (spanRange g) s') :=
    fun i => algebraMap _ _ (Ideal.Quotient.mk (spanRange g) (Gx i)) with hXb
  have hxmon : CompletedCoordinateChart.monomial Xb α = algebraMap (MvPolynomial (Fin n ⊕ Fin N) κ ⧸ spanRange g) _
      (Ideal.Quotient.mk (spanRange g) (∏ j, X (Sum.inl j) ^ α (ι j))) := by
    rw [CompletedCoordinateChart.monomial, prod_pow_eq_prod_pow_comp_of_injective Xb α ι hι hsupp, map_prod, map_prod]
    simp only [map_pow, hXb, hGxι']
  refine ⟨Localization.Away (Ideal.Quotient.mk (spanRange g) s'), inferInstance, inferInstance, inferInstance, Xb,
    (Ideal.quotEquivOfEq (by rw [hxmon])).trans eb0, ?_, fun i => ?_⟩
  · rw [hxmon]; exact isSMulRegular_localizationAway_quotient_of_dvd g _ s s' (dvd_mul_right s _) h2
  · rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, hXb, heb0, hΘ0a, hGxψ, hCE]

end LocalTiltPresentation
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
