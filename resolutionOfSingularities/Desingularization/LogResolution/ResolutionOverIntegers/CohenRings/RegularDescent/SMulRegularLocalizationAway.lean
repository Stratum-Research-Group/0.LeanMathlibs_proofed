import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LocalizationAtPrimeEquality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.AdicCompletionSpanMap
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace LocalTiltPresentation

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient MvPolynomial

universe u

theorem prod_pow_eq_prod_pow_comp_of_injective {R : Type*} [CommMonoid R] {r n : ℕ} (y : Fin r → R) (α : Fin r → ℕ) (ι : Fin n → Fin r)
    (hι : Function.Injective ι) (hsupp : ∀ i, α i ≠ 0 → ∃ j, ι j = i) :
    ∏ i, y i ^ α i = ∏ j, y (ι j) ^ α (ι j) := by
  classical
  rw [← Finset.prod_image (f := fun i => y i ^ α i) (fun a _ b _ h => hι h)]
  symm
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ hi
  have hα : α i = 0 := by
    by_contra h
    obtain ⟨j, rfl⟩ := hsupp i h
    exact hi (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  simp [hα]

theorem isSMulRegular_localizationAway_quotient_of_dvd {P : Type*} [CommRing P] {k : ℕ} (g : Fin k → P) (w s s' : P) (hss : s ∣ s')
    (h2 : ∀ G, G * w ∈ spanRange g → s * G ∈ spanRange g) :
    IsSMulRegular (Localization.Away (Ideal.Quotient.mk (spanRange g) s'))
      (algebraMap (P ⧸ spanRange g) (Localization.Away (Ideal.Quotient.mk (spanRange g) s'))
        (Ideal.Quotient.mk (spanRange g) w)) := by
  have key : ∀ d : Localization.Away (Ideal.Quotient.mk (spanRange g) s'),
      algebraMap (P ⧸ spanRange g) (Localization.Away (Ideal.Quotient.mk (spanRange g) s'))
        (Ideal.Quotient.mk (spanRange g) w) * d = 0 → d = 0 := by
    intro d hd
    obtain ⟨⟨D, t⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers (Ideal.Quotient.mk (spanRange g) s')) d
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective D
    simp only at hd ⊢
    rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_zero_iff] at hd
    obtain ⟨⟨_, l, rfl⟩, hl⟩ := hd
    simp only [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hl
    have h3 := h2 (s' ^ l * G) (by
      rw [show s' ^ l * G * w = s' ^ l * (w * G) by ring]
      exact hl)
    obtain ⟨c, hc⟩ := hss
    rw [IsLocalization.mk'_eq_zero_iff]
    refine ⟨⟨Ideal.Quotient.mk (spanRange g) s' ^ (l + 1), l + 1, rfl⟩, ?_⟩
    simp only [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    rw [show s' ^ (l + 1) * G = c * (s * (s' ^ l * G)) by rw [hc]; ring]
    exact Ideal.mul_mem_left _ _ h3
  intro a b hab
  simp only [smul_eq_mul] at hab
  have hz := key (a - b) (by rw [mul_sub, hab, sub_self])
  exact sub_eq_zero.mp hz

end LocalTiltPresentation
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
