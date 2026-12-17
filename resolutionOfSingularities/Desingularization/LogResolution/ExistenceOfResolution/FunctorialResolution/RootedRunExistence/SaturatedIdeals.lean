import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.FiberConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.EtalePullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.RootedIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.SaturatedIdeals
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.saturation {R : Type*} [CommRing R] (A : Ideal R) (t : R) : Ideal R where
  carrier := {g | ∃ k : ℕ, t ^ k * g ∈ A}
  add_mem' := by
    rintro a b ⟨k, hk⟩ ⟨m, hm⟩
    refine ⟨k + m, ?_⟩
    have e : t ^ (k + m) * (a + b) = t ^ m * (t ^ k * a) + t ^ k * (t ^ m * b) := by ring
    rw [e]; exact A.add_mem (A.mul_mem_left _ hk) (A.mul_mem_left _ hm)
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c a ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have e : t ^ k * (c • a) = c * (t ^ k * a) := by rw [smul_eq_mul]; ring
    rw [e]; exact A.mul_mem_left _ hk

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.saturation_map {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (f : R) [IsLocalization.Away f S]
    (A : Ideal R) (t : R) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.saturation A t).map (algebraMap R S) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.saturation (A.map (algebraMap R S)) (algebraMap R S t) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    rintro g ⟨k, hk⟩
    exact ⟨k, by rw [← map_pow, ← map_mul]; exact Ideal.mem_map_of_mem _ hk⟩
  · rintro y ⟨k, hk⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) y
    change IsLocalization.mk' S a s ∈ _
    change _ * IsLocalization.mk' S a s ∈ _ at hk
    have h1 : algebraMap R S (t ^ k * a) ∈ A.map (algebraMap R S) := by
      have e : algebraMap R S (t ^ k * a) =
          (algebraMap R S t) ^ k * IsLocalization.mk' S a s * algebraMap R S s := by
        rw [mul_assoc, IsLocalization.mk'_spec, map_mul, map_pow]
      rw [e]; exact Ideal.mul_mem_right _ _ hk
    obtain ⟨⟨x, c⟩, hx⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) S).mp h1
    rw [← map_mul] at hx
    obtain ⟨d, hd⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers f) S).mp hx
    have h2 : a * ((c : R) * d) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.saturation A t := ⟨k, by
      have e : t ^ k * (a * ((c : R) * d)) = (d : R) * (t ^ k * a * c) := by ring
      rw [e, hd]; exact A.mul_mem_left _ x.2⟩
    have hu : IsUnit (algebraMap R S ((s : R) * ((c : R) * d))) :=
      IsLocalization.map_units S (⟨_, mul_mem s.2 (mul_mem c.2 d.2)⟩ : Submonoid.powers f)
    have hy : IsLocalization.mk' S a s = algebraMap R S (a * ((c : R) * d)) * ↑(hu.unit⁻¹) := by
      rw [Units.eq_mul_inv_iff_mul_eq, IsUnit.unit_spec, map_mul, ← mul_assoc, IsLocalization.mk'_spec, ← map_mul]
    rw [hy]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ h2)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.saturationSheaf {X : Scheme.{u}} (A : X.IdealSheafData) (t : Γ(X, ⊤)) : X.IdealSheafData where
  ideal U := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.saturation (A.ideal U) (X.presheaf.map (homOfLE le_top).op t)
  map_ideal_basicOpen U f := by
    have := U.2.isLocalization_basicOpen f
    have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.saturation_map (S := Γ(X, X.basicOpen f)) f (A.ideal U) (X.presheaf.map (homOfLE le_top).op t)
    refine h.trans ?_
    congr 1
    · exact A.map_ideal_basicOpen U f
    · change (X.presheaf.map (homOfLE (X.basicOpen_le f)).op) ((X.presheaf.map (homOfLE le_top).op) t) = _
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]
      rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.SaturatedIdeals
