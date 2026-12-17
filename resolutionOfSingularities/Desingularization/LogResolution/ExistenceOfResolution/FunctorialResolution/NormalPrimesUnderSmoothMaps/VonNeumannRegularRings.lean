import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.VonNeumannRegularRings
section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.IsVonNeumannRegular (L : Type*) [CommRing L] : Prop :=
  ∀ x : L, ∃ e : L, e * e = e ∧ x * e = x ∧ IsUnit (x + 1 - e)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.isVonNeumannRegular_pi {I : Type*} (A : I → Type*) [∀ i, CommRing (A i)]
    (hA : ∀ i (a : A i), a ≠ 0 → IsUnit a) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.IsVonNeumannRegular (∀ i, A i) := by
  classical
  intro x
  refine ⟨fun i => if x i = 0 then 0 else 1, ?_, ?_, ?_⟩
  · funext i
    by_cases h : x i = 0 <;> simp [h]
  · funext i
    by_cases h : x i = 0 <;> simp [h]
  · rw [Pi.isUnit_iff]
    intro i
    by_cases h : x i = 0
    · simp [h]
    · simpa [h] using hA i _ h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.isVonNeumannRegular_of_ringEquiv {L L' : Type*} [CommRing L] [CommRing L'] (f : L ≃+* L') (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.IsVonNeumannRegular L') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.IsVonNeumannRegular L := by
  intro x
  obtain ⟨e, h1, h2, h3⟩ := h (f x)
  refine ⟨f.symm e, ?_, ?_, ?_⟩
  · rw [← map_mul, h1]
  · apply f.injective
    simp [map_mul, h2]
  · have := h3.map f.symm
    simpa [map_add, map_sub, map_one] using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.isVonNeumannRegular_of_isArtinianRing_of_isReduced (L : Type*) [CommRing L] [IsArtinianRing L] [IsReduced L] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.IsVonNeumannRegular L := by
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.isVonNeumannRegular_of_ringEquiv (IsArtinianRing.equivPi L).toRingEquiv (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.isVonNeumannRegular_pi _ ?_)
  intro I a ha
  let := Ideal.Quotient.field I.asIdeal
  exact isUnit_iff_ne_zero.mpr ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.isDomain_localization_of_isVonNeumannRegular {T L : Type*} [CommRing T] [CommRing L]
    (ι : T →+* L) (hι : Function.Injective ι) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.IsVonNeumannRegular L)
    (hlift : ∀ e : L, e * e = e → ∃ t : T, ι t = e) (Q : Ideal T) [Q.IsPrime]
    (Y : Type*) [CommRing Y] [Algebra T Y] [IsLocalization.AtPrime Y Q] : IsDomain Y := by
  have := IsLocalization.AtPrime.isLocalRing Y Q
  have : NoZeroDivisors Y := by
    refine ⟨fun {a b} hab => ?_⟩
    obtain ⟨⟨a0, s⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl a
    obtain ⟨⟨b0, s'⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl b
    rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_zero_iff] at hab
    obtain ⟨⟨u, hu⟩, hu0⟩ := hab
    obtain ⟨e, he, hxe, hunit⟩ := hL (ι a0)
    obtain ⟨t, rfl⟩ := hlift e he
    by_cases h1t : 1 - t ∈ Q
    · have htQ : t ∉ Q := fun h => (Ideal.IsPrime.ne_top inferInstance)
        ((Ideal.eq_top_iff_one _).mpr (by simpa using Q.add_mem h h1t))
      right
      rw [IsLocalization.mk'_eq_zero_iff]
      refine ⟨⟨u * t, Q.primeCompl.mul_mem hu htQ⟩, ?_⟩
      have key : ι (u * t * b0) * (ι a0 + 1 - ι t) = ι (u * (a0 * b0)) := by
        simp only [map_mul]
        linear_combination (ι u * ι b0) * hxe - (ι u * ι b0) * he
      rw [hu0, map_zero] at key
      have := (hunit.mul_left_eq_zero).mp key
      exact hι (by rw [this, map_zero])
    · left
      rw [IsLocalization.mk'_eq_zero_iff]
      refine ⟨⟨1 - t, h1t⟩, hι ?_⟩
      simp only [map_mul, map_sub, map_one, map_zero]
      linear_combination -hxe
  exact NoZeroDivisors.to_isDomain Y

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.VonNeumannRegularRings
