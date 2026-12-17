import Mathlib
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAtPrimeEquiv
universe u v

section

open IsLocalRing

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.exists_localizationAtPrime_equiv {B : Type u} {U : Type v} [CommRing B] [CommRing U] [IsLocalRing U] (β : B →+* U)
    (hinj : Function.Injective β)
    (hsurj : ∀ u : U, ∃ x s, β s ∉ maximalIdeal U ∧ u * β s = β x) :
    ∃ e : Localization.AtPrime ((maximalIdeal U).comap β) ≃+* U, ∀ x, e (algebraMap B _ x) = β x := by
  letI : Algebra B U := β.toAlgebra
  have hmap : ∀ x, algebraMap B U x = β x := fun x => rfl
  have : IsLocalization.AtPrime U ((maximalIdeal U).comap β) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨s, hs⟩
      rw [hmap]
      change s ∉ (maximalIdeal U).comap β at hs
      rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hs
      exact hs
    · intro u
      obtain ⟨x, s, hs, h⟩ := hsurj u
      exact ⟨⟨x, ⟨s, by change s ∉ (maximalIdeal U).comap β; rwa [Ideal.mem_comap]⟩⟩, h⟩
    · intro x y h
      exact ⟨1, by rw [hinj h]⟩
  let E := IsLocalization.algEquiv ((maximalIdeal U).comap β).primeCompl
    (Localization.AtPrime ((maximalIdeal U).comap β)) U
  exact ⟨E.toRingEquiv, fun x => E.commutes x⟩

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAtPrimeEquiv
