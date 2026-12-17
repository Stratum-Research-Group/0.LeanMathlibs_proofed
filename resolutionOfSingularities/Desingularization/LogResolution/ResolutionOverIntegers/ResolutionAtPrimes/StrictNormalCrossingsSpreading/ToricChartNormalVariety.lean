import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.BoundaryMonoid
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BoundaryComponents
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.ToricChartComponents

def LogRegularOfDVR (k : Type u) [CommRing k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K]
  (π : IdealSheaf k K) (ξ : Subalgebra k K) (g : K), IsChartPoint ξ → g ∈ ξ → g ≠ 0 → ¬ IsUnitIn ξ g →
  (∀ y : K, y ≠ 0 → ∃ n : ℤ, IsUnitIn ξ (y / g ^ n)) → radicalIn ξ (π ξ) = radicalIn ξ {g} → IsLogRegular π ξ

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem exists_isUnitIn_div_zpow {ξ : Subalgebra k K} (hfrac : ∀ y : K, ∃ a ∈ ξ, ∃ b ∈ ξ, b ≠ 0 ∧ y = a / b) {g : K}
    (hg0 : g ≠ 0) (hpos : ∀ x ∈ ξ, x ≠ 0 → ∃ n : ℤ, 0 ≤ n ∧ IsUnitIn ξ (x / g ^ n)) {y : K} (hy : y ≠ 0) :
    ∃ n : ℤ, IsUnitIn ξ (y / g ^ n) := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac y
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hy (zero_div b)
  obtain ⟨n₁, -, h₁⟩ := hpos a ha ha0
  obtain ⟨n₂, -, h₂⟩ := hpos b hb hb0
  refine ⟨n₁ - n₂, ?_⟩
  have key := LocalToricChart.isUnitIn_div h₁ h₂
  rwa [show a / g ^ n₁ / (b / g ^ n₂) = a / b / g ^ (n₁ - n₂) by
    rw [zpow_sub₀ hg0]; field_simp] at key

theorem isChartPoint_and_exists_eq_div_of_isNormalVariety {V : PointSpace k K} (hV : IsNormalVariety V) {ξ : Subalgebra k K} (hξ : ξ ∈ V) :
    IsChartPoint ξ ∧ ∀ y : K, ∃ a ∈ ξ, ∃ b ∈ ξ, b ≠ 0 ∧ y = a / b := by
  obtain ⟨s, -, -, hs, hVeq⟩ := hV.1
  rw [hVeq] at hξ
  simp only [Set.mem_iUnion] at hξ
  obtain ⟨A', hA's, hξA'⟩ := hξ
  refine ⟨⟨A', hs A' hA's, hξA'⟩, fun y => ?_⟩
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := (hs A' hA's).2.1 y
  exact ⟨a, le_of_mem_spec hξA' ha, b, le_of_mem_spec hξA' hb, hb0, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.ToricChartComponents
