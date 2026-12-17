import Mathlib
namespace Desingularization.FunctorialResolution.FormalTubes.ChartRegularity

open Polynomial

theorem isIntegral_of_isIntegral_image {A C A' C' : Type*} [CommRing A] [CommRing C] [CommRing A'] [CommRing C']
    [Algebra A C] [Algebra A' C'] (ψA : A →+* A') (hψA : Function.Surjective ψA) (ψ : C →+* C')
    (hcomm : (algebraMap A' C').comp ψA = ψ.comp (algebraMap A C))
    {E x₀ : C} (hker : ∀ w, ψ w = 0 → w * E = 0) (hX : x₀ * E = x₀)
    (hint : IsIntegral A' (ψ x₀)) : IsIntegral A x₀ := by
  obtain ⟨p', hp'm, hp'⟩ := hint
  obtain ⟨p, hpmap, -, hpm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective hψA p') hp'm
  have hψp : ψ (Polynomial.eval₂ (algebraMap A C) x₀ p) = 0 := by
    rw [Polynomial.hom_eval₂, ← hcomm, ← Polynomial.eval₂_map, hpmap]
    exact hp'
  have hE := hker _ hψp
  refine ⟨Polynomial.X * p, Polynomial.monic_X.mul hpm, ?_⟩
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_X]
  calc x₀ * Polynomial.eval₂ (algebraMap A C) x₀ p
      = x₀ * E * Polynomial.eval₂ (algebraMap A C) x₀ p := by rw [hX]
    _ = x₀ * (Polynomial.eval₂ (algebraMap A C) x₀ p * E) := by ring
    _ = 0 := by rw [hE, mul_zero]

variable {R : Type*} [CommRing R] {e : R}

theorem away_idempotent_algebraMap_eq_zero_iff (he : IsIdempotentElem e) (a : R) :
    algebraMap R (Localization.Away e) a = 0 ↔ e * a = 0 := by
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers e)]
  constructor
  · rintro ⟨⟨m, hm'⟩, hm⟩
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 hm'
    change e ^ n * a = 0 at hm
    cases n with
    | zero => rw [pow_zero, one_mul] at hm; rw [hm, mul_zero]
    | succ n => rwa [he.pow_succ_eq] at hm
  · intro h
    exact ⟨⟨e, Submonoid.mem_powers e⟩, h⟩

theorem away_idempotent_algebraMap_self (he : IsIdempotentElem e) :
    algebraMap R (Localization.Away e) e = 1 := by
  have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away e) e
  refine hu.mul_left_cancel ?_
  rw [← map_mul, he.eq, mul_one]

theorem away_idempotent_surjective (he : IsIdempotentElem e) :
    Function.Surjective (algebraMap R (Localization.Away e)) := by
  intro z
  obtain ⟨⟨x, y⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers e) z
  refine ⟨x, ?_⟩
  dsimp only
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).1 y.2
  have hy : algebraMap R (Localization.Away e) (y : R) = 1 := by
    rw [← hn, map_pow, away_idempotent_algebraMap_self he, one_pow]
  rw [← IsLocalization.mk'_spec (Localization.Away e) x y, hy, mul_one]

theorem away_idempotent_isDomain (he : IsIdempotentElem e) (q : Ideal R) [hq : q.IsPrime]
    (hmem : ∀ a, e * a = 0 ↔ a ∈ q) : IsDomain (Localization.Away e) := by
  have hsurj := away_idempotent_surjective he
  have hne : (1 : Localization.Away e) ≠ 0 := by
    intro h
    rw [← map_one (algebraMap R (Localization.Away e)),
      away_idempotent_algebraMap_eq_zero_iff he, hmem] at h
    exact hq.ne_top ((Ideal.eq_top_iff_one q).2 h)
  haveI : Nontrivial (Localization.Away e) := ⟨⟨1, 0, hne⟩⟩
  haveI : NoZeroDivisors (Localization.Away e) := by
    refine ⟨fun {x y} hxy => ?_⟩
    obtain ⟨a, rfl⟩ := hsurj x
    obtain ⟨b, rfl⟩ := hsurj y
    rw [← map_mul, away_idempotent_algebraMap_eq_zero_iff he, hmem] at hxy
    simp only [away_idempotent_algebraMap_eq_zero_iff he, hmem]
    exact hq.mem_or_mem hxy
  exact NoZeroDivisors.to_isDomain _

theorem away_idempotent_isIntegrallyClosed [IsIntegrallyClosed R] (he : IsIdempotentElem e)
    [IsDomain (Localization.Away e)] : IsIntegrallyClosed (Localization.Away e) := by
  have hS1 : algebraMap R (Localization.Away e) e = 1 := away_idempotent_algebraMap_self he
  have hsurj := away_idempotent_surjective he
  have hM : nonZeroDivisors R ≤
      (nonZeroDivisors (Localization.Away e)).comap (algebraMap R (Localization.Away e)) := by
    intro r hr
    refine mem_nonZeroDivisors_of_ne_zero ?_
    intro h0
    rw [away_idempotent_algebraMap_eq_zero_iff he] at h0
    have h1 : e = 0 := mem_nonZeroDivisors_iff_right.1 hr e h0
    have h2 : (1 : Localization.Away e) = 0 := by rw [← hS1, h1, map_zero]
    exact one_ne_zero h2
  let ψ : FractionRing R →+* FractionRing (Localization.Away e) :=
    IsLocalization.map (FractionRing (Localization.Away e)) (algebraMap R (Localization.Away e)) hM
  have hψ : ∀ r : R, ψ (algebraMap R (FractionRing R) r) =
      algebraMap (Localization.Away e) (FractionRing (Localization.Away e))
        (algebraMap R (Localization.Away e) r) := fun r =>
    IsLocalization.map_eq hM r
  have hcomm : (algebraMap (Localization.Away e) (FractionRing (Localization.Away e))).comp
      (algebraMap R (Localization.Away e)) = ψ.comp (algebraMap R (FractionRing R)) := by
    ext r
    exact (hψ r).symm
  have hker : ∀ w : FractionRing R, ψ w = 0 → w * algebraMap R (FractionRing R) e = 0 := by
    intro w hw
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (nonZeroDivisors R) w
    simp only at hrs
    have h1 : algebraMap (Localization.Away e) (FractionRing (Localization.Away e))
        (algebraMap R (Localization.Away e) r) = 0 := by
      rw [← hψ, ← hrs, map_mul, hw, zero_mul]
    have h2 : algebraMap R (Localization.Away e) r = 0 :=
      IsFractionRing.injective (Localization.Away e) (FractionRing (Localization.Away e))
        (by rw [h1, map_zero])
    rw [away_idempotent_algebraMap_eq_zero_iff he] at h2
    refine (IsLocalization.map_units (FractionRing R) s).mul_right_cancel ?_
    rw [zero_mul, mul_right_comm, hrs, ← map_mul, mul_comm r e, h2, map_zero]
  rw [isIntegrallyClosed_iff (FractionRing (Localization.Away e))]
  intro y hy
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (Localization.Away e)) y
  simp only at hab
  obtain ⟨a', rfl⟩ := hsurj a
  obtain ⟨b', hb'⟩ := hsurj (b : Localization.Away e)
  have hb'' : b' * e + (1 - e) ∈ nonZeroDivisors R := by
    rw [mem_nonZeroDivisors_iff_right]
    intro z hz
    have hee : e * e = e := he.eq
    have h1 : z * b' * e = 0 := by
      have h0 : (z * (b' * e + (1 - e))) * e = 0 := by rw [hz, zero_mul]
      linear_combination h0 + (z - z * b') * hee
    have h2 : algebraMap R (Localization.Away e) z = 0 := by
      have h3 : algebraMap R (Localization.Away e) (z * b') = 0 := by
        rw [away_idempotent_algebraMap_eq_zero_iff he]
        linear_combination h1
      rw [map_mul, hb'] at h3
      exact mem_nonZeroDivisors_iff_right.1 b.2 _ h3
    rw [away_idempotent_algebraMap_eq_zero_iff he] at h2
    linear_combination hz - (b' - 1) * h2
  let b₀ : nonZeroDivisors R := ⟨b' * e + (1 - e), hb''⟩
  have hb₀ : algebraMap R (Localization.Away e) (b₀ : R) = b := by
    show algebraMap R (Localization.Away e) (b' * e + (1 - e)) = b
    rw [map_add, map_mul, map_sub, map_one, hS1, hb', mul_one, sub_self, add_zero]
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : FractionRing R,
      x₀ * algebraMap R (FractionRing R) (b₀ : R) = algebraMap R (FractionRing R) (a' * e) :=
    ⟨_, IsLocalization.mk'_spec (FractionRing R) (a' * e) b₀⟩
  have hψx : ψ x₀ = y := by
    refine (IsLocalization.map_units (FractionRing (Localization.Away e)) b).mul_right_cancel ?_
    rw [hab, ← hb₀, ← hψ, ← map_mul, hx₀, hψ, map_mul, hS1, mul_one]
  have hX : x₀ * algebraMap R (FractionRing R) e = x₀ := by
    refine (IsLocalization.map_units (FractionRing R) b₀).mul_right_cancel ?_
    rw [mul_right_comm, hx₀, ← map_mul, mul_assoc, he.eq]
  have hint : IsIntegral (Localization.Away e) (ψ x₀) := hψx ▸ hy
  have hx₀int := isIntegral_of_isIntegral_image (algebraMap R (Localization.Away e)) hsurj ψ
    hcomm hker hX hint
  obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff (FractionRing R)).1 ‹_› hx₀int
  exact ⟨algebraMap R (Localization.Away e) r, by rw [← hψ, hr, hψx]⟩

end Desingularization.FunctorialResolution.FormalTubes.ChartRegularity
