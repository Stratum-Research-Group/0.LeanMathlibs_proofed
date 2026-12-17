import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FaceOfFunctional
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K} {p : ℕ}
  {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ}

theorem zpow_mem_of_nonneg {ξ : Subalgebra k K} {g : K} (hg : g ∈ ξ) {n : ℤ} (hn : 0 ≤ n) : g ^ n ∈ ξ := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  rw [zpow_natCast]
  exact ξ.pow_mem hg m

theorem exists_isUnitIn_div_zpow (hA : IsNormalAffineChart A) {ξ : Subalgebra k K} (hξA : ξ ∈ spec A) {g : K} (hg0 : g ≠ 0)
    (hpos : ∀ x ∈ ξ, x ≠ 0 → ∃ n : ℤ, 0 ≤ n ∧ IsUnitIn ξ (x / g ^ n)) {y : K} (hy : y ≠ 0) :
    ∃ n : ℤ, IsUnitIn ξ (y / g ^ n) := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 y
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hy (zero_div b)
  obtain ⟨n₁, -, h₁⟩ := hpos a (le_of_mem_spec hξA ha) ha0
  obtain ⟨n₂, -, h₂⟩ := hpos b (le_of_mem_spec hξA hb) hb0
  refine ⟨n₁ - n₂, ?_⟩
  have := LocalToricChart.isUnitIn_div h₁ h₂
  rwa [show a / g ^ n₁ / (b / g ^ n₂) = a / b / g ^ (n₁ - n₂) by
    rw [zpow_sub₀ hg0]; field_simp] at this

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality
