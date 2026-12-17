import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.StalkIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AssociatedPoints.AvoidingAssociatedPrimes
section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AssociatedPoints.mem_of_mul_mem_of_not_mem_associatedPrimes {A : Type*} [CommRing A] [IsNoetherianRing A] (I : Ideal A) (g : A)
    (hg : ∀ p ∈ associatedPrimes A (A ⧸ I), g ∉ p) (a : A) (h : g * a ∈ I) : a ∈ I := by
  have hreg : IsSMulRegular (A ⧸ I) g := by
    by_contra hn
    have hmem : g ∈ ⋃ p ∈ associatedPrimes A (A ⧸ I), (p : Set A) := by
      rw [biUnion_associatedPrimes_eq_compl_regular A (A ⧸ I)]
      exact hn
    simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop] at hmem
    obtain ⟨p, hp, hgp⟩ := hmem
    exact hg p hp hgp
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  apply hreg
  show g • _ = g • (0 : A ⧸ I)
  rw [smul_zero, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem]
  exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AssociatedPoints.mem_map_of_mul_mem_localization {A S : Type*} [CommRing A] [CommRing S] [Algebra A S] (M : Submonoid A)
    [IsLocalization M S] (I : Ideal A) (g : A) (hg : ∀ a, g * a ∈ I → a ∈ I) (r : S)
    (h : algebraMap A S g * r ∈ I.map (algebraMap A S)) : r ∈ I.map (algebraMap A S) := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective M r
  dsimp only at h ⊢
  rw [IsLocalization.mul_mk'_eq_mk'_of_mul,
    IsLocalization.mk'_mem_map_algebraMap_iff (M := M) (S := S)] at h
  rw [IsLocalization.mk'_mem_map_algebraMap_iff (M := M) (S := S)]
  obtain ⟨m, hm, hmI⟩ := h
  exact ⟨m, hm, hg _ (by convert hmI using 1; ring)⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AssociatedPoints.AvoidingAssociatedPrimes
