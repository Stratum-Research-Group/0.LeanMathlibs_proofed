import Mathlib

noncomputable section

namespace LargeCharacteristic

open IsLocalRing

theorem formalFibreTransfer_equiv {S T : Type*} [CommRing S] [CommRing T] (ψ : S →+* T)
    (hψ : Function.Surjective ψ) (y : Ideal T) [y.IsPrime] (a : Ideal S)
    (ha : RingHom.ker ψ ≤ a) :
    ∃ e : (Localization.AtPrime (y.comap ψ) ⧸
        a.map (algebraMap S (Localization.AtPrime (y.comap ψ)))) ≃+*
        (Localization.AtPrime y ⧸ (a.map ψ).map (algebraMap T (Localization.AtPrime y))),
      ∀ s : S, e (Ideal.Quotient.mk _ (algebraMap S _ s)) =
        Ideal.Quotient.mk _ (algebraMap T (Localization.AtPrime y) (ψ s)) := by
  set L := Localization.localRingHom (y.comap ψ) y ψ rfl with hL
  set F := (Ideal.Quotient.mk ((a.map ψ).map (algebraMap T (Localization.AtPrime y)))).comp L
    with hF
  have hFs : ∀ s : S, F (algebraMap S _ s) =
      Ideal.Quotient.mk _ (algebraMap T (Localization.AtPrime y) (ψ s)) := by
    intro s
    simp [hF, hL, Localization.localRingHom_to_map]
  have hsurj : Function.Surjective F := by
    intro z
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨t, ⟨u, hu⟩⟩, rfl⟩ := IsLocalization.mk'_surjective y.primeCompl z
    obtain ⟨s, rfl⟩ := hψ t
    obtain ⟨v, rfl⟩ := hψ u
    have hv : v ∈ (y.comap ψ).primeCompl := hu
    refine ⟨IsLocalization.mk' (Localization.AtPrime (y.comap ψ)) s ⟨v, hv⟩, ?_⟩
    simp [hF, hL, Localization.localRingHom_mk']
  have hker : RingHom.ker F = a.map (algebraMap S (Localization.AtPrime (y.comap ψ))) := by
    apply le_antisymm
    · intro z hz
      obtain ⟨⟨s, ⟨v, hv⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (y.comap ψ).primeCompl z
      rw [RingHom.mem_ker, hF, RingHom.comp_apply, hL, Localization.localRingHom_mk',
        Ideal.Quotient.eq_zero_iff_mem] at hz
      have h1 := Ideal.mul_mem_right (algebraMap T (Localization.AtPrime y) (ψ v)) _ hz
      rw [IsLocalization.mk'_spec] at h1
      rw [IsLocalization.mem_map_algebraMap_iff y.primeCompl] at h1
      obtain ⟨⟨⟨w, hw⟩, ⟨u, hu⟩⟩, hwu⟩ := h1
      simp only at hwu
      rw [← map_mul, IsLocalization.eq_iff_exists y.primeCompl] at hwu
      obtain ⟨⟨c, hc⟩, hc'⟩ := hwu
      simp only at hc'
      obtain ⟨x, hxa, rfl⟩ := (Ideal.mem_map_iff_of_surjective ψ hψ).mp hw
      obtain ⟨u', rfl⟩ := hψ u
      obtain ⟨c', rfl⟩ := hψ c
      have hmem : s * (c' * u') ∈ a := by
        have hk : s * (c' * u') - c' * x ∈ RingHom.ker ψ := by
          rw [RingHom.mem_ker, map_sub, map_mul, map_mul, map_mul]
          rw [show ψ s * (ψ c' * ψ u') = ψ c' * (ψ s * ψ u') by ring, hc', sub_self]
        have := a.add_mem (ha hk) (a.mul_mem_left c' hxa)
        simpa using this
      have hcu : c' * u' ∈ (y.comap ψ).primeCompl := by
        intro h
        have h : ψ (c' * u') ∈ y := h
        rw [map_mul] at h
        rcases Ideal.IsPrime.mem_or_mem inferInstance h with h | h
        · exact hc h
        · exact hu h
      rw [IsLocalization.mem_map_algebraMap_iff (y.comap ψ).primeCompl]
      refine ⟨⟨⟨s * (c' * u'), hmem⟩, ⟨v * (c' * u'), Submonoid.mul_mem _ hv hcu⟩⟩, ?_⟩
      simp only [map_mul, ← mul_assoc]
      rw [IsLocalization.mk'_spec]
    · rw [Ideal.map_le_iff_le_comap]
      intro s hs
      rw [Ideal.mem_comap, RingHom.mem_ker, hFs, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hs)
  exact ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj),
    fun s => by rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]; exact hFs s⟩

theorem formalFibreTransfer_equiv' {S T : Type*} [CommRing S] [CommRing T] (ψ : S →+* T)
    (hψ : Function.Surjective ψ) (y : Ideal T) [y.IsPrime] (a : Ideal S)
    (ha : RingHom.ker ψ ≤ a) (I₁ : Ideal (Localization.AtPrime (y.comap ψ)))
    (I₂ : Ideal (Localization.AtPrime y))
    (h₁ : a.map (algebraMap S (Localization.AtPrime (y.comap ψ))) = I₁)
    (h₂ : (a.map ψ).map (algebraMap T (Localization.AtPrime y)) = I₂) :
    ∃ e : (Localization.AtPrime (y.comap ψ) ⧸ I₁) ≃+* (Localization.AtPrime y ⧸ I₂),
      ∀ s : S, e (Ideal.Quotient.mk _ (algebraMap S _ s)) =
        Ideal.Quotient.mk _ (algebraMap T (Localization.AtPrime y) (ψ s)) := by
  subst h₁ h₂
  exact formalFibreTransfer_equiv ψ hψ y a ha

end LargeCharacteristic

end
