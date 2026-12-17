import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.LocalizationAwayKernel
section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.exists_mul_mem_of_map_le_map {S : Type*} [CommRing S] [IsNoetherianRing S] (I J : Ideal S) (z : Ideal S) [z.IsPrime]
    (h : I.map (algebraMap S (Localization.AtPrime z)) ≤ J.map (algebraMap S (Localization.AtPrime z))) :
    ∃ s ∉ z, ∀ a ∈ I, s * a ∈ J := by
  obtain ⟨T, hT⟩ := (IsNoetherian.noetherian I : I.FG)
  have hgen : ∀ t ∈ T, ∃ u ∉ z, u * t ∈ J := by
    intro t ht
    have htI : t ∈ I := hT ▸ Ideal.subset_span ht
    have hmem := h (Ideal.mem_map_of_mem _ htI)
    rw [IsLocalization.algebraMap_mem_map_algebraMap_iff z.primeCompl] at hmem
    obtain ⟨u, hu, hut⟩ := hmem
    exact ⟨u, hu, hut⟩
  classical
  choose! u hu huJ using hgen
  refine ⟨∏ t ∈ T, u t, ?_, ?_⟩
  · exact (Submonoid.prod_mem z.primeCompl (fun t ht => hu t ht) : _ ∈ z.primeCompl)
  · intro a ha
    rw [← hT] at ha
    refine Submodule.span_induction (fun t ht => ?_) (by simp) (fun x y _ _ hx hy => ?_)
      (fun c x _ hx => ?_) ha
    · rw [← Finset.prod_erase_mul _ _ ht, mul_assoc]
      exact J.mul_mem_left _ (huJ t ht)
    · rw [mul_add]
      exact J.add_mem hx hy
    · rw [smul_eq_mul, mul_left_comm]
      exact J.mul_mem_left _ hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.ker_away_map_eq {S B S' B' : Type*} [CommRing S] [CommRing B] [CommRing S'] [CommRing B'] [Algebra S S']
    [Algebra B B'] (ψ : S →+* B) (s : S) [IsLocalization.Away s S'] [IsLocalization.Away (ψ s) B']
    (J : Ideal S) (hJ : J ≤ RingHom.ker ψ) (hs : ∀ a ∈ RingHom.ker ψ, s * a ∈ J) :
    RingHom.ker (IsLocalization.Away.map S' B' ψ s) = J.map (algebraMap S S') := by
  have hker := IsLocalization.ker_map (M := Submonoid.powers s) (S := S') B' ψ
    (by rw [Submonoid.map_powers])
  refine (show RingHom.ker (IsLocalization.Away.map S' B' ψ s) = _ from hker).trans (le_antisymm ?_ ?_)
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    have hsa := hs a ha
    have hu : IsUnit (algebraMap S S' s) := IsLocalization.Away.algebraMap_isUnit s
    rw [Ideal.mem_comap]
    obtain ⟨v, hv⟩ := hu.exists_left_inv
    have hrw : algebraMap S S' a = v * algebraMap S S' (s * a) := by
      rw [map_mul, ← mul_assoc, hv, one_mul]
    rw [hrw]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hsa)
  · exact Ideal.map_mono hJ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.away_map_surjective {S B S' B' : Type*} [CommRing S] [CommRing B] [CommRing S'] [CommRing B'] [Algebra S S']
    [Algebra B B'] (ψ : S →+* B) (hψ : Function.Surjective ψ) (s : S) [IsLocalization.Away s S']
    [IsLocalization.Away (ψ s) B'] : Function.Surjective (IsLocalization.Away.map S' B' ψ s) := by
  have : IsLocalization ((Submonoid.powers s).map ψ) B' := by
    rw [Submonoid.map_powers]
    infer_instance
  exact IsLocalization.map_surjective_of_surjective (Submonoid.powers s) S' B' hψ

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.LocalizationAwayKernel
