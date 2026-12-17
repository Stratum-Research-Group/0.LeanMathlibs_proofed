import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UniqueFactorizationRegularLocal.AuslanderBuchsbaum

universe u

theorem dvd_of_algebraMap_mem_span_away {R : Type u} [CommRing R] [IsDomain R] {x : R}
    (hx : Prime x) {b c : R} (hb : ¬ x ∣ b)
    (hc : algebraMap R (Localization.Away x) c ∈
      Ideal.span {algebraMap R (Localization.Away x) b}) : b ∣ c := by
  have hinj : Function.Injective (algebraMap R (Localization.Away x)) :=
    IsLocalization.injective (Localization.Away x)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hx.ne_zero)
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hc
  obtain ⟨⟨e, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers x) z
  have key : c * x ^ n = e * b := by
    apply hinj
    rw [map_mul, map_mul, ← hz, mul_right_comm, IsLocalization.mk'_spec]
  have hdvd : x ^ n ∣ e * b := ⟨c, by rw [← key, mul_comm]⟩
  obtain ⟨e', rfl⟩ := hx.pow_dvd_of_dvd_mul_right n hb hdvd
  refine ⟨e', ?_⟩
  have hxn : x ^ n ≠ 0 := pow_ne_zero n hx.ne_zero
  apply mul_right_cancel₀ hxn
  rw [key]
  ring

theorem uniqueFactorizationMonoid_of_prime_of_map_away (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] (x : R)
    (hx : Prime x)
    (h : ∀ (P : Ideal R), P.IsPrime → x ∉ P → ∀ a : R, a ≠ 0 → P ∈ (Ideal.span {a}).minimalPrimes →
      ∃ p : R, P.map (algebraMap R (Localization.Away x)) =
        Ideal.span {algebraMap R (Localization.Away x) p}) :
    UniqueFactorizationMonoid R := by
  classical
  have hinj : Function.Injective (algebraMap R (Localization.Away x)) :=
    IsLocalization.injective (Localization.Away x)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hx.ne_zero)
  rw [UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime]
  intro P hPbot hP
  by_cases hxP : x ∈ P
  · exact ⟨x, hxP, hx⟩
  obtain ⟨a, haP, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hPbot
  have hle : Ideal.span {a} ≤ P := (Ideal.span_singleton_le_iff_mem _).2 haP
  obtain ⟨P0, hP0min, hP0le⟩ := Ideal.exists_minimalPrimes_le hle
  have hP0 : P0.IsPrime := hP0min.1.1
  have hxP0 : x ∉ P0 := fun hh => hxP (hP0le hh)
  have haP0 : a ∈ P0 := hP0min.1.2 (Ideal.mem_span_singleton_self a)
  obtain ⟨p, hp⟩ := h P0 hP0 hxP0 a ha0 hP0min
  have hdisj : Disjoint ((Submonoid.powers x : Submonoid R) : Set R) (P0 : Set R) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact hxP0 (hP0.mem_of_pow_mem n hn)
  have hcomap : (P0.map (algebraMap R (Localization.Away x))).comap
      (algebraMap R (Localization.Away x)) = P0 :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers x) _ hP0 hdisj
  have hpP0 : p ∈ P0 := by
    rw [← hcomap, Ideal.mem_comap, hp]
    exact Ideal.mem_span_singleton_self _
  have hp0 : p ≠ 0 := by
    rintro rfl
    have : algebraMap R (Localization.Away x) a ∈ P0.map (algebraMap R (Localization.Away x)) :=
      Ideal.mem_map_of_mem _ haP0
    rw [hp, map_zero, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at this
    exact ha0 (hinj (by rw [this, map_zero]))
  have hfin : FiniteMultiplicity x p := FiniteMultiplicity.of_prime_left hx hp0
  obtain ⟨b, hb⟩ := pow_multiplicity_dvd x p
  set j := multiplicity x p with hj
  have hxb : ¬ x ∣ b := by
    rintro ⟨c, rfl⟩
    apply hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self j)
    exact ⟨c, by rw [hb, pow_succ]; ring⟩
  have hbP0 : b ∈ P0 := by
    rw [hb] at hpP0
    rcases hP0.mem_or_mem hpP0 with h1 | h1
    · exact absurd (hP0.mem_of_pow_mem j h1) hxP0
    · exact h1
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hp0 (by rw [hb, mul_zero])
  have hspan : P0.map (algebraMap R (Localization.Away x)) =
      Ideal.span {algebraMap R (Localization.Away x) b} := by
    rw [hp, hb, map_mul, mul_comm]
    exact Ideal.span_singleton_mul_right_unit
      ((IsLocalization.map_units (Localization.Away x) (⟨x ^ j, j, rfl⟩ : Submonoid.powers x))) _
  have hQ : (Ideal.span {algebraMap R (Localization.Away x) b}).IsPrime := by
    rw [← hspan]
    exact IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers x) _ P0 hP0 hdisj
  refine ⟨b, hP0le hbP0, hb0, ?_, ?_⟩
  · intro hu
    exact hP0.ne_top (Ideal.eq_top_of_isUnit_mem _ hbP0 hu)
  · intro c d hcd
    have hmem : algebraMap R (Localization.Away x) (c * d) ∈
        Ideal.span {algebraMap R (Localization.Away x) b} := by
      obtain ⟨e, he⟩ := hcd
      rw [he, map_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    rw [map_mul] at hmem
    rcases hQ.mem_or_mem hmem with h1 | h1
    · exact Or.inl (dvd_of_algebraMap_mem_span_away hx hxb h1)
    · exact Or.inr (dvd_of_algebraMap_mem_span_away hx hxb h1)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UniqueFactorizationRegularLocal.AuslanderBuchsbaum
