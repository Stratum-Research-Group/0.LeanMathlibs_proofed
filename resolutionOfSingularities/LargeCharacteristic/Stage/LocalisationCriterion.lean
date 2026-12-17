import Mathlib

noncomputable section

namespace LargeCharacteristic

theorem isLocalization_atPrime_of_pow_mul {A B : Type*} [CommRing A] [CommRing B] (ψ : A →+* B)
    (hψ : Function.Injective ψ) (q' : Ideal B) [q'.IsPrime] (t₀ : A) (ht : ψ t₀ ∉ q')
    (hsurj : ∀ x : B, ∃ (K : ℕ) (f : A), x * ψ t₀ ^ K = ψ f) :
    letI := ((algebraMap B (Localization.AtPrime q')).comp ψ).toAlgebra
    IsLocalization.AtPrime (Localization.AtPrime q') (q'.comap ψ) := by
  letI := ((algebraMap B (Localization.AtPrime q')).comp ψ).toAlgebra
  have hal : ∀ a : A, algebraMap A (Localization.AtPrime q') a =
      algebraMap B (Localization.AtPrime q') (ψ a) := fun a => rfl
  have hpow : ∀ K : ℕ, ψ t₀ ^ K ∉ q' := fun K h => ht (Ideal.IsPrime.mem_of_pow_mem ‹_› _ h)
  refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
  · rintro ⟨a, ha⟩
    exact IsLocalization.map_units (Localization.AtPrime q') (⟨ψ a, ha⟩ : q'.primeCompl)
  · intro z
    obtain ⟨⟨x, ⟨y, hy⟩⟩, hz⟩ := IsLocalization.surj q'.primeCompl z
    obtain ⟨K, f, hf⟩ := hsurj x
    obtain ⟨K', g, hg⟩ := hsurj y
    have hgq : g * t₀ ^ K ∈ (q'.comap ψ).primeCompl := by
      intro h
      rw [SetLike.mem_coe, Ideal.mem_comap, map_mul, map_pow, ← hg] at h
      rcases Ideal.IsPrime.mem_or_mem ‹_› h with h | h
      · rcases Ideal.IsPrime.mem_or_mem ‹_› h with h | h
        exacts [hy h, hpow K' h]
      · exact hpow K h
    refine ⟨⟨f * t₀ ^ K', ⟨_, hgq⟩⟩, ?_⟩
    simp only [hal, map_mul, map_pow, ← hf, ← hg]
    simp only at hz
    rw [← hz]
    ring
  · intro a b hab
    rw [hal, hal] at hab
    obtain ⟨⟨c, hc⟩, hc'⟩ := (IsLocalization.eq_iff_exists q'.primeCompl _).1 hab
    obtain ⟨K, h, hh⟩ := hsurj c
    have hhq : h ∈ (q'.comap ψ).primeCompl := by
      intro h'
      rw [SetLike.mem_coe, Ideal.mem_comap, ← hh] at h'
      rcases Ideal.IsPrime.mem_or_mem ‹_› h' with h' | h'
      exacts [hc h', hpow K h']
    refine ⟨⟨h, hhq⟩, hψ ?_⟩
    simp only [map_mul, ← hh]
    simp only at hc'
    rw [mul_right_comm, hc', mul_right_comm]

section

open Polynomial

attribute [local instance] Polynomial.algebra

theorem polynomial_isLocalization_atPrime_map_C {A : Type*} [CommRing A] (q : Ideal A) [q.IsPrime] :
    IsLocalization.AtPrime (Localization.AtPrime ((IsLocalRing.maximalIdeal (Localization.AtPrime q)).map
      (C : Localization.AtPrime q →+* Polynomial (Localization.AtPrime q))))
      (q.map (C : A →+* Polynomial A)) := by
  set P := (IsLocalRing.maximalIdeal (Localization.AtPrime q)).map
      (C : Localization.AtPrime q →+* Polynomial (Localization.AtPrime q)) with hP
  haveI := Polynomial.isLocalization q.primeCompl (Localization.AtPrime q)
  have h := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
    (q.primeCompl.map (C : A →+* Polynomial A)) (Localization.AtPrime P) P
  have hcomap : P.comap (algebraMap (Polynomial A) (Polynomial (Localization.AtPrime q))) =
      q.map (C : A →+* Polynomial A) := by
    ext f
    rw [Ideal.mem_comap, hP, Ideal.mem_map_C_iff, Ideal.mem_map_C_iff, Polynomial.algebraMap_def]
    simp only [Polynomial.coe_mapRingHom, Polynomial.coeff_map]
    exact forall_congr' fun n => IsLocalization.AtPrime.to_map_mem_maximal_iff _ q _
  unfold IsLocalization.AtPrime at h ⊢
  have e : (q.map (C : A →+* Polynomial A)).primeCompl =
      (P.comap (algebraMap (Polynomial A) (Polynomial (Localization.AtPrime q)))).primeCompl :=
    Submonoid.ext fun x => by rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hcomap]
  rw [e]
  exact h

end

end LargeCharacteristic

end
