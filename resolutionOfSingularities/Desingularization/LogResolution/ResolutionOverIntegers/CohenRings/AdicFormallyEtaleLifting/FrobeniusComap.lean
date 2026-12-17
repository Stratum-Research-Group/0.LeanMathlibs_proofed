import Mathlib

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AssociatedGradedDimension

theorem injective_of_surjective_of_ringKrullDim_eq {D R : Type*} [CommRing D] [IsDomain D] [CommRing R]
    (f : D →+* R) (hf : Function.Surjective f)
    (hdim : ringKrullDim R = ringKrullDim D) (hfin : ringKrullDim D < ⊤) :
    Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  by_contra h0
  have hnzd : r ∈ nonZeroDivisors D := mem_nonZeroDivisors_of_ne_zero h0
  have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hnzd
  have hker : Ideal.span {r} ≤ RingHom.ker f := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hr
  have hsurj : Function.Surjective (Ideal.Quotient.lift (Ideal.span {r}) f hker) := by
    intro y
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩
  have h2 := ringKrullDim_le_of_surjective _ hsurj
  have h3 : ringKrullDim D + 1 ≤ ringKrullDim D := by
    calc ringKrullDim D + 1 = ringKrullDim R + 1 := by rw [hdim]
      _ ≤ ringKrullDim (D ⧸ Ideal.span {r}) + 1 := add_le_add_left h2 1
      _ ≤ ringKrullDim D := h1
  have h4 : (0 : WithBot ℕ∞) ≤ ringKrullDim D := ringKrullDim_nonneg_of_nontrivial
  generalize ringKrullDim D = d at h3 h4 hfin
  induction d using WithBot.recBotCoe with
  | bot => exact absurd h4 (by simp)
  | coe n =>
    induction n using ENat.recTopCoe with
    | top => exact absurd hfin (by simp)
    | coe m =>
      have e : ((m : ℕ∞) : WithBot ℕ∞) + 1 = (((m + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
        push_cast; rfl
      rw [e] at h3
      have h5 := ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp h3)
      omega

theorem comap_frobenius_apply {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [ExpChar B p]
    (P : PrimeSpectrum B) : PrimeSpectrum.comap (frobenius B p) P = P := by
  ext x
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, frobenius_def]
  exact ⟨fun h => P.isPrime.mem_of_pow_mem _ h,
    fun h => P.asIdeal.pow_mem_of_mem h _ (Fact.out : p.Prime).pos⟩

theorem comap_bijective_of_comp_eq_frobenius {p : ℕ} [Fact p.Prime] {B C : Type*} [CommRing B]
    [CommRing C] [ExpChar B p] [ExpChar C p] (σ : B →+* C) (ρ : C →+* B)
    (h1 : ρ.comp σ = frobenius B p) (h2 : σ.comp ρ = frobenius C p) :
    Function.Bijective (PrimeSpectrum.comap ρ) := by
  have l1 : ∀ P : PrimeSpectrum B, PrimeSpectrum.comap σ (PrimeSpectrum.comap ρ P) = P := by
    intro P
    have e : PrimeSpectrum.comap σ (PrimeSpectrum.comap ρ P) =
        PrimeSpectrum.comap (ρ.comp σ) P := by
      ext x; rfl
    rw [e, h1, comap_frobenius_apply]
  have l2 : ∀ P : PrimeSpectrum C, PrimeSpectrum.comap ρ (PrimeSpectrum.comap σ P) = P := by
    intro P
    have e : PrimeSpectrum.comap ρ (PrimeSpectrum.comap σ P) =
        PrimeSpectrum.comap (σ.comp ρ) P := by
      ext x; rfl
    rw [e, h2, comap_frobenius_apply]
  exact ⟨Function.LeftInverse.injective l1, Function.RightInverse.surjective l2⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AssociatedGradedDimension
