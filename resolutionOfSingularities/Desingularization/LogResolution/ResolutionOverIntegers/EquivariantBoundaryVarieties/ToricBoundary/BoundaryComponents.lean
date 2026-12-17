import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ZpowUnitQuotients
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

section
variable {ξ : Subalgebra k K} {g : K} (hgξ : g ∈ ξ) (hg0 : g ≠ 0) (hgu : ¬ IsUnitIn ξ g)
  (hall : ∀ y : K, y ≠ 0 → ∃ n : ℤ, IsUnitIn ξ (y / g ^ n))

include hgξ hgu in
theorem nonneg_of_isUnitIn_div_zpow {x : K} (hx : x ∈ ξ) {n : ℤ} (h : IsUnitIn ξ (x / g ^ n)) : 0 ≤ n := by
  by_contra hn
  push Not at hn
  have hmem : g ^ (-n) ∈ ξ := zpow_mem_of_nonneg hgξ (by omega)
  rw [div_eq_mul_inv, ← zpow_neg] at h
  have := LocalToricChart.eq_zero_of_isUnitIn_zpow hgξ hgu (LocalToricChart.isUnitIn_right_of_isUnitIn_mul hx hmem h)
  omega

include hgξ hg0 hgu hall in
theorem mem_spanIn_singleton_of_mem_nonUnitsIn {f : K} (hf : f ∈ nonUnitsIn ξ) : f ∈ spanIn ξ {g} := by
  by_cases hf0 : f = 0
  · rw [hf0]; exact (Submodule.span ξ {g}).zero_mem
  obtain ⟨n, hn⟩ := hall f hf0
  have hn0 := nonneg_of_isUnitIn_div_zpow hgξ hgu hf.1 hn
  rcases eq_or_lt_of_le hn0 with h | h
  · rw [← h, zpow_zero, div_one] at hn; exact absurd hn hf.2
  refine LocalToricChart.mem_spanIn_singleton.2 ⟨f / g ^ n * g ^ (n - 1),
    ξ.mul_mem hn.1 (zpow_mem_of_nonneg hgξ (by omega)), ?_⟩
  rw [mul_assoc, ← zpow_add_one₀ hg0, sub_add_cancel, div_mul_cancel₀ _ (zpow_ne_zero _ hg0)]

include hgξ hall in
theorem subset_of_radicalIn_eq_radicalIn_singleton {π : IdealSheaf k K} {c : K} (hcξ : c ∈ ξ) (hcu : ¬ IsUnitIn ξ c) (hrad : radicalIn ξ (π ξ) = radicalIn ξ {c}) :
    π ξ ⊆ ξ := by
  intro x hx
  by_contra hxξ
  have hx0 : x ≠ 0 := by rintro rfl; exact hxξ ξ.zero_mem
  obtain ⟨n, hn⟩ := hall x hx0
  by_cases hn0 : 0 ≤ n
  · apply hxξ
    have : x = x / g ^ n * g ^ n := by
      have hg0' : g ^ n ≠ 0 := by
        intro h; rw [h, div_zero] at hn; exact hn.2.1 rfl
      rw [div_mul_cancel₀ _ hg0']
    rw [this]; exact ξ.mul_mem hn.1 (zpow_mem_of_nonneg hgξ hn0)
  have hinv : x⁻¹ ∈ ξ := by
    have : x⁻¹ = (x / g ^ n)⁻¹ * g ^ (-n) := by
      rw [inv_div, zpow_neg, div_mul_eq_mul_div, mul_inv_cancel₀]
      · rw [one_div]
      · intro h; rw [h, div_zero] at hn; exact hn.2.1 rfl
    rw [this]; exact ξ.mul_mem hn.2.2 (zpow_mem_of_nonneg hgξ (by omega))
  have h1 : (1 : K) ∈ spanIn ξ (π ξ) := by
    have := Submodule.smul_mem (Submodule.span ξ (π ξ)) (⟨x⁻¹, hinv⟩ : ↥ξ) (Submodule.subset_span hx)
    rwa [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel₀ hx0] at this
  have h1r : (1 : K) ∈ radicalIn ξ (π ξ) := ⟨ξ.one_mem, 1, by rw [pow_one]; exact h1⟩
  rw [hrad] at h1r
  exact hcu (LocalToricChart.isUnitIn_of_mem_radicalIn hcξ h1r (LocalToricChart.isUnitIn_one ξ))

include hgξ hgu hall in
theorem isMonomialGenerator_of_mem_boundaryMonoid {π : IdealSheaf k K} (hgM : g ∈ boundaryMonoid π ξ) : LocalToricChart.IsMonomialGenerator π ξ g := by
  refine ⟨hgM, hgu, fun m hm => ?_⟩
  obtain ⟨n, hn⟩ := hall m hm.2.1
  have h := nonneg_of_isUnitIn_div_zpow hgξ hgu hm.1 hn
  exact ⟨n.toNat, by rw [← zpow_natCast, Int.toNat_of_nonneg h]; exact hn⟩

include hgξ hg0 hgu hall in
theorem isBoundaryComponent_of_mem_boundaryMonoid {π : IdealSheaf k K} (hgM : g ∈ boundaryMonoid π ξ) (hgood : IsLogRegular π ξ) : IsBoundaryComponent π ξ := by
  refine ⟨⟨hgood, fun f hf => ⟨hf.1, 1, ?_⟩⟩, g, hgM, hgu, (isMonomialGenerator_of_mem_boundaryMonoid hgξ hgu hall hgM).2.2⟩
  rw [pow_one]
  exact Submodule.span_mono (show ({g} : Set K) ⊆ nonUnitsIn ξ ∩ boundaryMonoid π ξ from
    Set.singleton_subset_iff.2 ⟨⟨hgξ, hgu⟩, hgM⟩) (mem_spanIn_singleton_of_mem_nonUnitsIn hgξ hg0 hgu hall hf)

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality
