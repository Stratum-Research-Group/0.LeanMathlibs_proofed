import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LocalizationAtPrimeMembership
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace LocalTiltPresentation

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient

theorem exists_ringEquiv_localizationAway_quotient_of_ker {P E : Type*} [CommRing P] [CommRing E] {k : ℕ} (g : Fin k → P) (w s : P) (Θ0 : P →+* E)
    (hg : ∀ j, Θ0 (g j) = 0) (hw : Θ0 w = 0) (hs : IsUnit (Θ0 s))
    (hsurj : ∀ e, ∃ (G : P) (m : ℕ), Θ0 G = e * Θ0 s ^ m)
    (hker : ∀ G, Θ0 G = 0 → ∃ m : ℕ, s ^ m * G ∈ spanRange g ⊔ Ideal.span {w}) :
    ∃ eb : Localization.Away (Ideal.Quotient.mk (spanRange g) s) ⧸
        Ideal.span { (algebraMap (P ⧸ spanRange g) (Localization.Away (Ideal.Quotient.mk (spanRange g) s))
          (Ideal.Quotient.mk (spanRange g) w)) } ≃+* E,
      ∀ G, eb (Ideal.Quotient.mk _ (algebraMap (P ⧸ spanRange g) _ (Ideal.Quotient.mk (spanRange g) G))) = Θ0 G := by
  classical
  set sD : P ⧸ spanRange g := Ideal.Quotient.mk (spanRange g) s with hsD
  have hΘg : spanRange g ≤ RingHom.ker Θ0 := by
    rw [spanRange, Ideal.span_le]; rintro _ ⟨j, rfl⟩; exact hg j
  obtain ⟨Θ1, hΘ1⟩ : ∃ Θ1 : P ⧸ spanRange g →+* E, ∀ G, Θ1 (Ideal.Quotient.mk _ G) = Θ0 G :=
    ⟨Ideal.Quotient.lift _ Θ0 (fun a ha => hΘg ha), fun G => Ideal.Quotient.lift_mk _ _ _⟩
  have hΘ1s : Θ1 sD = Θ0 s := hΘ1 s
  have hs1 : IsUnit (Θ1 sD) := by rw [hΘ1s]; exact hs
  obtain ⟨Θ2, hΘ2⟩ : ∃ Θ2 : Localization.Away sD →+* E, ∀ d, Θ2 (algebraMap _ _ d) = Θ1 d :=
    ⟨IsLocalization.Away.lift sD hs1, fun d => IsLocalization.Away.lift_eq sD hs1 d⟩
  set wR : Localization.Away sD := algebraMap _ _ (Ideal.Quotient.mk (spanRange g) w) with hwR
  have hΘw : Θ2 wR = 0 := by rw [hwR, hΘ2, hΘ1, hw]
  obtain ⟨Θ3, hΘ3⟩ : ∃ Θ3 : Localization.Away sD ⧸ Ideal.span {wR} →+* E,
      ∀ r, Θ3 (Ideal.Quotient.mk _ r) = Θ2 r :=
    ⟨Ideal.Quotient.lift _ Θ2 (fun a ha => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [map_mul, hΘw, mul_zero]), fun r => Ideal.Quotient.lift_mk _ _ _⟩
  have hsR : IsUnit (algebraMap (P ⧸ spanRange g) (Localization.Away sD) sD) :=
    IsLocalization.Away.algebraMap_isUnit sD
  have hsurj3 : Function.Surjective Θ3 := by
    intro e
    obtain ⟨G, m, hG⟩ := hsurj e
    refine ⟨Ideal.Quotient.mk _ (IsLocalization.mk' (Localization.Away sD) (Ideal.Quotient.mk (spanRange g) G)
      (⟨sD ^ m, Submonoid.pow_mem _ (Submonoid.mem_powers sD) m⟩ : Submonoid.powers sD)), ?_⟩
    rw [hΘ3]
    have hspec := IsLocalization.mk'_spec (Localization.Away sD) (Ideal.Quotient.mk (spanRange g) G)
      (⟨sD ^ m, Submonoid.pow_mem _ (Submonoid.mem_powers sD) m⟩ : Submonoid.powers sD)
    have h2 := congrArg Θ2 hspec
    simp only [map_mul, hΘ2, map_pow, hΘ1, hΘ1s, hG] at h2
    exact (hs.pow m).mul_left_inj.mp h2
  have hker : ∀ c, Θ3 c = 0 → c = 0 := by
    intro c hc
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [hΘ3] at hc
    obtain ⟨⟨d, t⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers sD) r
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective d
    have hspec := IsLocalization.mk'_spec (Localization.Away sD) (Ideal.Quotient.mk (spanRange g) G) t
    have h0 : Θ0 G = 0 := by
      have h2 := congrArg Θ2 hspec
      simp only at hc
      rw [map_mul, hc, zero_mul, hΘ2, hΘ1] at h2
      exact h2.symm
    obtain ⟨m', hm'⟩ := hker G h0
    obtain ⟨j1, hj1, j2, hj2, hsum⟩ := Submodule.mem_sup.mp hm'
    obtain ⟨c2, rfl⟩ := Ideal.mem_span_singleton'.mp hj2
    have hD : Ideal.Quotient.mk (spanRange g) (s ^ m' * G) = Ideal.Quotient.mk (spanRange g) (c2 * w) := by
      rw [← hsum, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hj1, zero_add]
    have hR : algebraMap _ (Localization.Away sD) sD ^ m' *
        algebraMap _ (Localization.Away sD) (Ideal.Quotient.mk (spanRange g) G) =
        algebraMap _ (Localization.Away sD) (Ideal.Quotient.mk (spanRange g) c2) * wR := by
      have := congrArg (algebraMap (P ⧸ spanRange g) (Localization.Away sD)) hD
      simpa only [map_mul, map_pow, hwR] using this
    obtain ⟨u, hu⟩ := hsR.pow m'
    have hG' : algebraMap _ (Localization.Away sD) (Ideal.Quotient.mk (spanRange g) G) =
        ↑u⁻¹ * (algebraMap _ (Localization.Away sD) (Ideal.Quotient.mk (spanRange g) c2) * wR) := by
      rw [← hR, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
    show Ideal.Quotient.mk _ _ = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    show IsLocalization.mk' (Localization.Away sD) (Ideal.Quotient.mk (spanRange g) G) t ∈ _
    rw [IsLocalization.mk'_eq_mul_mk'_one, hG']
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _
      (Ideal.mem_span_singleton_self _)))
  have hinj : Function.Injective Θ3 := by
    intro a b hab
    apply sub_eq_zero.mp (hker (a - b) ?_)
    rw [Θ3.map_sub, hab, sub_self]
  exact ⟨RingEquiv.ofBijective Θ3 ⟨hinj, hsurj3⟩,
    fun G => (hΘ3 _).trans ((hΘ2 _).trans (hΘ1 _))⟩

end LocalTiltPresentation
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
