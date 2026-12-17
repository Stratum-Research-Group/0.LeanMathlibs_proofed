import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.PolynomialApproximationJacobian
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.NewtonApproximation

theorem exists_quotient_hom_sq_dvd_sub_of_newton {P E : Type u} [CommRing P] [CommRing E] {π : E} (hπ : IsAdicComplete (Ideal.span {π}) E)
    (φ : P →+* E) {l : ℕ} (F : Fin l → P) (Dr : Fin l → IntDerivation P) (M : ℕ) (j : E) (hj : j ∣ π ^ M)
    (hj' : π ^ (2 * M + 2) ∣ φ (jacobianDet Dr F) - j) (hF : ∀ i, π ^ (2 * M + 2) ∣ φ (F i))
    (hN : φ (jacobianDet Dr F) ∣ π ^ M → ∃ ψ : P →+* E, (∀ i, ψ (F i) = 0) ∧ ∀ f, π ^ (2 * M + 2 - M) ∣ ψ f - φ f) :
    ∃ ψ : P ⧸ Ideal.span (Set.range F) →+* E, ∀ f, π ^ 2 ∣ ψ (Ideal.Quotient.mk _ f) - φ f := by
  obtain ⟨ψ, h1, h2⟩ := hN (dvd_pow_of_pow_succ_dvd_sub hπ hj ((pow_dvd_pow π (by omega)).trans hj'))
  refine ⟨Ideal.Quotient.lift _ ψ fun a ha => ?_, fun f => (pow_dvd_pow π (by omega)).trans (h2 f)⟩
  have hle : Ideal.span (Set.range F) ≤ RingHom.ker ψ :=
    Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h1 i)
  exact hle ha

theorem map_dvd_map_of_mem_span_sup_span {R E : Type u} [CommRing R] [CommRing E] (g : R →+* E) {l : ℕ} (F : Fin l → R) (hF : ∀ i, g (F i) = 0)
    {x y : R} (h : x ∈ Ideal.span {y} ⊔ Ideal.span (Set.range F)) : g y ∣ g x := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
  have hle : Ideal.span (Set.range F) ≤ RingHom.ker g :=
    Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hF i)
  rw [map_add, (RingHom.mem_ker).1 (hle hb), add_zero]
  exact map_dvd g (Ideal.mem_span_singleton.1 ha)

theorem exists_dvd_sub_algebraMap_of_dvd_sub_one {A : Type u} [CommRing A] (ε : A) (c : Localization.Away ε) (h : c ∣ algebraMap A _ ε - 1)
    (d : Localization.Away ε) : ∃ a : A, c ∣ d - algebraMap A _ a := by
  obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj ε d
  refine ⟨a, ?_⟩
  have h2 := h.trans (sub_dvd_pow_sub_pow (algebraMap A (Localization.Away ε) ε) 1 k)
  rw [← ha]
  convert (h2.mul_left d).neg_right using 1
  ring

theorem dvd_of_sq_dvd_sub_of_sq_dvd_sub {E : Type u} [CommRing E] {c x y : E} (h1 : c ^ 2 ∣ x - y) (h2 : c ^ 2 ∣ y - c) : c ∣ x := by
  have := dvd_add ((dvd_pow_self c two_ne_zero).trans (dvd_add h1 h2)) (dvd_refl c)
  convert this using 1; ring

variable {κ : Type u} [Field κ] {m N l M : ℕ}
  {F : Fin l → MvPolynomialOverPowerSeries κ m N} {s : Fin l → Fin m ⊕ Fin N} {π : MvPolynomialOverPowerSeries κ m N} {F0 : Fin l → MvPolynomialOverPolynomial κ m N} {π0 : MvPolynomialOverPolynomial κ m N}

theorem exists_quotient_powerSeries_hom_approx (hF : ∀ i, F i - mapToPowerSeries κ m N (F0 i) ∈ tIdealOverPowerSeries κ m N ^ (2 * M + 2))
    (hπ : π - mapToPowerSeries κ m N π0 ∈ tIdealOverPowerSeries κ m N ^ (2 * M + 2))
    (hj : jacobianDet (pderivOverPowerSeries κ m N ∘ s) F - mapToPowerSeries κ m N (jacobianDet (pderivOverPolynomial κ m N ∘ s) F0) ∈ tIdealOverPowerSeries κ m N ^ (2 * M + 2))
    {C : Type u} [CommRing C] (g : MvPolynomialOverPolynomial κ m N →+* C) (hB : IsAdicComplete (Ideal.span {g π0}) C)
    (hgt : ∀ i, g π0 ∣ g (tVarOverPolynomial κ N i)) (hgF : ∀ i, g (F0 i) = 0) (hgj : g (jacobianDet (pderivOverPolynomial κ m N ∘ s) F0) ∣ g π0 ^ M) :
    ∃ ga0 : MvPolynomialOverPowerSeries κ m N ⧸ Ideal.span (Set.range F) →+* C,
      (∀ x, g π0 ^ 2 ∣ ga0 (Ideal.Quotient.mk _ (mapToPowerSeries κ m N x)) - g x) ∧ g π0 ∣ ga0 (Ideal.Quotient.mk _ π) := by
  obtain ⟨G, hG⟩ := exists_mvPolynomialOverPowerSeries_lift (Ideal.span {g π0}) g fun i => Ideal.mem_span_singleton.2 (hgt i)
  have hGt : ∀ i, g π0 ∣ G (tVarOverPowerSeries κ N i) := fun i => by rw [← mapToPowerSeries_tVarOverPolynomial, hG]; exact hgt i
  have hGT : ∀ n x x0, x - mapToPowerSeries κ m N x0 ∈ tIdealOverPowerSeries κ m N ^ n → g π0 ^ n ∣ G x - g x0 := fun n x x0 hx => by
    have := pow_dvd_of_mem_span_pow _ G (g π0) hGt n hx
    rwa [map_sub, hG] at this
  have hdvd : ∀ i, g π0 ^ (2 * M + 2) ∣ G (F i) := fun i => by
    have := hGT _ _ _ (hF i)
    rwa [hgF, sub_zero] at this
  obtain ⟨ga0, h⟩ := exists_quotient_hom_sq_dvd_sub_of_newton hB G F (pderivOverPowerSeries κ m N ∘ s) M _ hgj (hGT _ _ _ hj) hdvd fun hj2 => by
    obtain ⟨ψ, h0, -, h1⟩ := newtonLemmaOverPowerSeries κ m N C (g π0) hB G hGt l F s M (2 * M + 2) (by omega) hj2 hdvd
    exact ⟨ψ, h0, h1⟩
  exact ⟨ga0, fun x => by rw [← hG x]; exact h _, dvd_of_sq_dvd_sub_of_sq_dvd_sub (h π) ((pow_dvd_pow _ (by omega)).trans (hGT _ _ _ hπ))⟩

theorem exists_quotient_polynomial_hom_approx (hF : ∀ i, F i - mapToPowerSeries κ m N (F0 i) ∈ tIdealOverPowerSeries κ m N ^ (2 * M + 2))
    (hπ : π - mapToPowerSeries κ m N π0 ∈ tIdealOverPowerSeries κ m N ^ (2 * M + 2))
    (hj : jacobianDet (pderivOverPowerSeries κ m N ∘ s) F - mapToPowerSeries κ m N (jacobianDet (pderivOverPolynomial κ m N ∘ s) F0) ∈ tIdealOverPowerSeries κ m N ^ (2 * M + 2))
    (ht : ∀ i, tVarOverPowerSeries κ N i ∈ Ideal.span {π} ⊔ Ideal.span (Set.range F))
    (hM : π ^ M ∈ Ideal.span {jacobianDet (pderivOverPowerSeries κ m N ∘ s) F} ⊔ Ideal.span (Set.range F))
    {E : Type u} [CommRing E] (lam : MvPolynomialOverPowerSeries κ m N →+* E) (hE : IsAdicComplete (Ideal.span {lam π}) E) (hlF : ∀ i, lam (F i) = 0) :
    ∃ be0 : MvPolynomialOverPolynomial κ m N ⧸ Ideal.span (Set.range F0) →+* E,
      (∀ x, lam π ^ 2 ∣ be0 (Ideal.Quotient.mk _ x) - lam (mapToPowerSeries κ m N x)) ∧ lam π ^ 2 ∣ lam (mapToPowerSeries κ m N π0) - lam π ∧
      lam π ∣ be0 (Ideal.Quotient.mk _ π0) ∧
      (∀ ε, ε - 1 ∈ Ideal.span {Ideal.Quotient.mk _ π0} ⊔ (tIdealOverPolynomial κ m N).map (Ideal.Quotient.mk _) → IsUnit (be0 ε)) ∧
      ∀ x, ∃ x0, lam π ∣ lam (mapToPowerSeries κ m N x0) - lam x := by
  have hlt : ∀ i, lam π ∣ lam (tVarOverPowerSeries κ N i) := fun i => map_dvd_map_of_mem_span_sup_span lam F hlF (ht i)
  have hφ : ∀ n x x0, x - mapToPowerSeries κ m N x0 ∈ tIdealOverPowerSeries κ m N ^ n → lam π ^ n ∣ lam (mapToPowerSeries κ m N x0) - lam x :=
    fun n x x0 h => by
      have := (pow_dvd_of_mem_span_pow _ lam _ hlt n h).neg_right
      rwa [map_sub, neg_sub] at this
  have hlF0 : ∀ i, lam π ^ (2 * M + 2) ∣ (lam.comp (mapToPowerSeries κ m N)) (F0 i) := fun i => by
    have := hφ _ _ _ (hF i)
    rwa [hlF, sub_zero] at this
  obtain ⟨be0, h⟩ := exists_quotient_hom_sq_dvd_sub_of_newton hE (lam.comp (mapToPowerSeries κ m N)) F0 (pderivOverPolynomial κ m N ∘ s) M (lam (jacobianDet (pderivOverPowerSeries κ m N ∘ s) F))
    (by rw [← map_pow]; exact map_dvd_map_of_mem_span_sup_span lam F hlF hM) (hφ _ _ _ hj) hlF0 fun hj2 => by
      obtain ⟨ψ, h0, -, h1⟩ :=
        newtonLemmaOverPolynomial κ m N E (lam π) hE (lam.comp (mapToPowerSeries κ m N)) l F0 s M (2 * M + 2) (by omega) hj2 hlF0
      exact ⟨ψ, h0, h1⟩
  have h1 : lam π ^ 2 ∣ lam (mapToPowerSeries κ m N π0) - lam π := (pow_dvd_pow _ (by omega)).trans (hφ _ _ _ hπ)
  have h2 := dvd_of_sq_dvd_sub_of_sq_dvd_sub (h π0) h1
  refine ⟨be0, h, h1, h2, fun ε hε => ?_, fun x => ?_⟩
  · have hle : Ideal.span {Ideal.Quotient.mk _ π0} ⊔ (tIdealOverPolynomial κ m N).map (Ideal.Quotient.mk _) ≤
        (Ideal.span {lam π}).comap be0 := by
      refine sup_le (Ideal.span_le.2 ?_) ?_
      · rintro _ rfl; exact Ideal.mem_span_singleton.2 h2
      · rw [Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        refine Ideal.mem_span_singleton.2 ?_
        have h3 : lam π ∣ (lam.comp (mapToPowerSeries κ m N)) (tVarOverPolynomial κ N i) := by
          rw [RingHom.comp_apply, mapToPowerSeries_tVarOverPolynomial]; exact hlt i
        have := dvd_add ((dvd_pow_self _ two_ne_zero).trans (h (tVarOverPolynomial κ N i))) h3
        rwa [sub_add_cancel] at this
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (hle hε)
    rw [RingHom.map_sub, map_one, sub_eq_iff_eq_add, add_comm] at hc
    rw [hc]; exact isUnit_one_add_mul hE c
  · obtain ⟨x0, hx⟩ := exists_sub_mapToPowerSeries_mem_pow 1 x
    exact ⟨x0, by have := hφ 1 x x0 hx; rwa [pow_one] at this⟩

theorem exists_ringEquiv_adicCompletion_associated {P E B : Type u} [CommRing P] [CommRing E] [CommRing B] [IsNoetherianRing B] (a : E) (φ : P →+* E)
    (μ : P →+* B) (π0 : P) (ga0 : E →+* AdicCompletion (Ideal.span {μ π0}) B) (be1 : B →+* AdicCompletion (Ideal.span {a}) E)
    (h1 : ∀ x, algebraMap B _ (μ π0) ^ 2 ∣ ga0 (φ x) - algebraMap B _ (μ x)) (h2 : algebraMap B _ (μ π0) ∣ ga0 a)
    (h3 : ∀ x, algebraMap E _ a ^ 2 ∣ be1 (μ x) - algebraMap E _ (φ x))
    (h4 : algebraMap E (AdicCompletion (Ideal.span {a}) E) a ^ 2 ∣ algebraMap E _ (φ π0) - algebraMap E _ a)
    (h5 : ∀ y : E, ∃ x, algebraMap E (AdicCompletion (Ideal.span {a}) E) a ∣ algebraMap E _ (φ x) - algebraMap E _ y)
    (h6 : ∀ d : B, ∃ x, μ π0 ∣ d - μ x) :
    ∃ e : AdicCompletion (Ideal.span {a}) E ≃+* AdicCompletion (Ideal.span {μ π0}) B,
      Associated (e (algebraMap E _ a)) (algebraMap B _ (μ π0)) := by
  have hE := isAdicComplete_adicCompletion_span_singleton a
  have hB := isAdicComplete_adicCompletion_span_singleton (μ π0)
  have := isNoetherianRing_adicCompletion_span_singleton (μ π0)
  obtain ⟨ga, hga⟩ := exists_adicCompletion_lift (Ideal.span {a}) (Ideal.span {algebraMap B _ (μ π0)}) ga0 (by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_span_singleton]; exact h2)
  obtain ⟨be, hbe⟩ := exists_adicCompletion_lift (Ideal.span {μ π0}) (Ideal.span {algebraMap E _ a}) be1 (by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_span_singleton]; exact dvd_of_sq_dvd_sub_of_sq_dvd_sub (h3 π0) h4)
  obtain ⟨hbij, hass⟩ := bijective_and_associated_of_approx hE hB be ga ((algebraMap E _).comp φ) ((algebraMap B _).comp μ) π0 rfl h4
    (fun x => by rw [RingHom.comp_apply, hbe]; exact h3 x) (fun x => by rw [RingHom.comp_apply, hga]; exact h1 x)
    (by rw [hga]; exact h2)
    (fun y => by
      obtain ⟨r, hr⟩ := exists_pow_dvd_sub_algebraMap a 1 y
      obtain ⟨x, hx⟩ := h5 r
      rw [pow_one] at hr
      exact ⟨x, by convert dvd_sub hr hx using 1; rw [RingHom.comp_apply]; ring⟩)
    (fun y => by
      obtain ⟨d, hd⟩ := exists_pow_dvd_sub_algebraMap (μ π0) 1 y
      obtain ⟨x, hx⟩ := h6 d
      have h7 := map_dvd (algebraMap B (AdicCompletion (Ideal.span {μ π0}) B)) hx
      rw [pow_one] at hd
      rw [map_sub] at h7
      exact ⟨x, by convert dvd_add hd h7 using 1; rw [RingHom.comp_apply]; ring⟩)
  refine ⟨(RingEquiv.ofBijective be hbij).symm, ?_⟩
  have h8 := hass.symm.map (RingEquiv.ofBijective be hbij).symm
  have e := (RingEquiv.ofBijective be hbij).symm_apply_apply (algebraMap B _ (μ π0))
  rw [RingEquiv.ofBijective_apply] at e
  rwa [e] at h8

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.NewtonApproximation
