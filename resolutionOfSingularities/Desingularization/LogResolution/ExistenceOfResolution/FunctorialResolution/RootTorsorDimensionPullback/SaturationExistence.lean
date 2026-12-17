import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PullbackConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.SaturationExistence
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.saturationIdeal {R : Type*} [CommRing R] (A : Ideal R) (t : R) : Ideal R where
  carrier := {g | ∃ k : ℕ, t ^ k * g ∈ A}
  add_mem' := by
    rintro a b ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    have : t ^ (k + l) * (a + b) = t ^ l * (t ^ k * a) + t ^ k * (t ^ l * b) := by ring
    rw [this]
    exact A.add_mem (A.mul_mem_left _ hk) (A.mul_mem_left _ hl)
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c a ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have : t ^ k * (c • a) = c * (t ^ k * a) := by rw [smul_eq_mul]; ring
    rw [this]
    exact A.mul_mem_left _ hk

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.saturationIdeal_map {R S : Type u} [CommRing R] [CommRing S] (ρ : R →+* S) (f : R)
    (hloc : @IsLocalization.Away R _ f S _ ρ.toAlgebra) (A : Ideal R) (t : R) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.saturationIdeal A t).map ρ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.saturationIdeal (A.map ρ) (ρ t) := by
  let _ := ρ.toAlgebra
  have hρ : algebraMap R S = ρ := rfl
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    rintro g ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← map_pow, ← map_mul]
    exact Ideal.mem_map_of_mem _ hk
  · rw [← IsLocalization.map_under (Submonoid.powers f) S (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.saturationIdeal (A.map ρ) (ρ t)), hρ,
      Ideal.map_le_iff_le_comap]
    rintro x ⟨k, hk⟩
    rw [hρ] at hk
    rw [← map_pow, ← map_mul, ← hρ, IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) S] at hk
    obtain ⟨⟨a, s⟩, hs⟩ := hk
    rw [← map_mul] at hs
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers f) S).1 hs
    obtain ⟨n, hn⟩ := c.2
    obtain ⟨m, hm⟩ := s.2
    simp only at hc hn hm
    have hmem : f ^ (n + m) * x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.saturationIdeal A t := by
      refine ⟨k, ?_⟩
      have : t ^ k * (f ^ (n + m) * x) = ↑c * (a : R) := by
        rw [← hc, ← hn]
        simp only [pow_add, ← hm]
        ring
      rw [this]
      exact A.mul_mem_left _ a.2
    have hu : IsUnit (ρ (f ^ (n + m))) := by
      rw [← hρ]
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (S := S) f).pow _
    show ρ x ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.saturationIdeal A t).map ρ
    obtain ⟨u, hu'⟩ := hu
    have : ρ x = ↑u⁻¹ * ρ (f ^ (n + m) * x) := by
      rw [map_mul, ← hu', ← mul_assoc, Units.inv_mul, one_mul]
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hmem)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.saturationSheafExists : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.SaturationSheafExists.{u} := by
  intro X A t
  refine ⟨{ ideal := fun W => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.saturationIdeal (A.ideal W) (X.presheaf.map (homOfLE le_top).op t),
            map_ideal_basicOpen := ?_ }, fun W g => Iff.rfl⟩
  intro U f
  have hloc := U.2.isLocalization_basicOpen f
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.saturationIdeal_map _ f hloc, A.map_ideal_basicOpen]
  congr 1
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.SaturationExistence
