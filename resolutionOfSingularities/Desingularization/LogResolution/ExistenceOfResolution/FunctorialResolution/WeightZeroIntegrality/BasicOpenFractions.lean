import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.Projections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.BasicChartGrading
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.BasicOpenFractions
open AlgebraicGeometry CategoryTheory

universe u

section

variable {Y : Scheme.{u}} (W : Y.affineOpens) (c : Γ(Y, W.1)) {O : Y.Opens} (hle : O ≤ W.1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.exists_pow_mul_eq_map_of_basicOpen (hO : O = Y.basicOpen c) (x : Γ(Y, O)) :
    ∃ (y : Γ(Y, W.1)) (m : ℕ), x * Y.presheaf.map (homOfLE hle).op c ^ m = Y.presheaf.map (homOfLE hle).op y := by
  subst hO
  have := W.2.isLocalization_basicOpen c
  obtain ⟨⟨y, ⟨_, m, rfl⟩⟩, hy⟩ := IsLocalization.surj (Submonoid.powers c) x
  refine ⟨y, m, ?_⟩
  rw [← map_pow]
  exact hy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.map_injective_of_basicOpen (hO : O = Y.basicOpen c) (hc : c ∈ nonZeroDivisors Γ(Y, W.1)) :
    Function.Injective (Y.presheaf.map (homOfLE hle).op).hom := by
  subst hO
  have := W.2.isLocalization_basicOpen c
  exact IsLocalization.injective (M := Submonoid.powers c) Γ(Y, Y.basicOpen c)
    (Submonoid.powers_le.mpr hc)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.map_mem_nonZeroDivisors_of_basicOpen (hO : O = Y.basicOpen c) {z : Γ(Y, W.1)} (hz : z ∈ nonZeroDivisors Γ(Y, W.1)) :
    Y.presheaf.map (homOfLE hle).op z ∈ nonZeroDivisors Γ(Y, O) := by
  subst hO
  have := W.2.isLocalization_basicOpen c
  exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers c) Γ(Y, Y.basicOpen c) hz

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.map_proj_zero_of_map_mem_zero {A B : Type u} [CommRing A] [CommRing B] (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜]
    (ℬ : ℤ → AddSubgroup B) [GradedRing ℬ] (φ : A →+* B) (hφ : ∀ j, ∀ x ∈ 𝒜 j, φ x ∈ ℬ j) {x : A}
    (hx : φ x ∈ ℬ 0) : φ (GradedRing.proj 𝒜 0 x) = φ x := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_map 𝒜 ℬ φ hφ x 0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_of_mem ℬ hx 0, if_pos rfl]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.BasicOpenFractions
