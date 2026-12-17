import LargeCharacteristic.Equivariant.Dictionary
import LargeCharacteristic.Stage.FirstStep

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace LargeCharacteristic.Equivariant

theorem map_annihilatorSum {R R' : Type*} [CommRing R] [CommRing R'] (ρ : R →+* R')
    (hρ : Function.Bijective ρ) : (annihilatorSum R).map ρ = annihilatorSum R' := by
  have hmin : minimalPrimes R = Ideal.comap ρ '' minimalPrimes R' := by
    have h := Ideal.comap_minimalPrimes_eq_of_surjective hρ.2 (⊥ : Ideal R')
    rw [Ideal.comap_bot_of_injective ρ hρ.1] at h
    exact h
  unfold annihilatorSum
  rw [Ideal.map_span]
  congr 1
  ext a'
  constructor
  · rintro ⟨a, ⟨P, hP, ha⟩, rfl⟩
    rw [hmin] at hP
    obtain ⟨P', hP', rfl⟩ := hP
    refine ⟨P', hP', fun y' hy' => ?_⟩
    obtain ⟨y, rfl⟩ := hρ.2 y'
    rw [← map_mul, ha y hy', map_zero]
  · rintro ⟨P', hP', ha'⟩
    obtain ⟨a, rfl⟩ := hρ.2 a'
    refine ⟨a, ⟨P'.comap ρ, hmin ▸ ⟨P', hP', rfl⟩, fun y hy => ?_⟩, rfl⟩
    apply hρ.1
    rw [map_mul, map_zero]
    exact ha' _ hy

variable {k : Type u} [Field k] {d : ℕ} {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))

theorem firstStageOn_isStableStage (hX : ResolutionHypotheses d f) (II : X.IdealSheafData) :
    IsStableStage f II (firstStageOn f hX II) := by
  intro φ hφ hf hIφ c
  have := hφ
  rw [inverseImageIdeal_eq_iff]
  intro U V hUV
  have hII := (inverseImageIdeal_eq_iff _ _ φ).1 hIφ U V hUV
  show (firstIdeal (II.ideal U) c).map _ = firstIdeal (II.ideal V) c
  unfold firstIdeal
  rw [Ideal.map_pow, Ideal.map_mul, hII, map_annihilatorSum _ (appLE_bijective φ U V hUV)]

end LargeCharacteristic.Equivariant

end
