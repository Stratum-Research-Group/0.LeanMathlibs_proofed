import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.RenamePresentation
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExtensionFixingPresentations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isFractionSubalgebra_adjoin_of_adjoin_eq_top {S : Set K} (h : IntermediateField.adjoin k S = ⊤) : IsFractionSubalgebra (Algebra.adjoin k S) := by
  intro x
  have hx : x ∈ IntermediateField.adjoin k S := by
    rw [h]
    exact IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  by_cases h0 : s = 0
  · refine ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero, ?_⟩
    rw [h0, div_zero, zero_div]
  · exact ⟨r, hr, s, hs, h0, rfl⟩

theorem isLocalizationOf_adjoin_image_union {K' : Type u} [Field K'] [Algebra k K'] (i : K →ₐ[k] K') {A R : Subalgebra k K}
    (h : IsLocalizationOf A R) (E : Set K') :
    IsLocalizationOf (Algebra.adjoin k (i '' (A : Set K) ∪ E)) (Algebra.adjoin k (i '' (R : Set K) ∪ E)) := by
  set A' := Algebra.adjoin k (i '' (A : Set K) ∪ E)
  set B := Algebra.adjoin k (i '' (R : Set K) ∪ E)
  have hAB : A' ≤ B := Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.image_mono h.1))
  refine ⟨hAB, ?_⟩
  let S : Subalgebra k K' :=
    { carrier := {x | ∃ a ∈ A', ∃ b ∈ A', IsUnitIn B b ∧ x = a / b}
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, hbu, rfl⟩ ⟨a', ha', b', hb', hbu', rfl⟩
        exact ⟨a * a', A'.mul_mem ha ha', b * b', A'.mul_mem hb hb', isUnitIn_mul hbu hbu',
          by rw [div_mul_div_comm]⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, b, hb, hbu, rfl⟩ ⟨a', ha', b', hb', hbu', rfl⟩
        exact ⟨a * b' + b * a', A'.add_mem (A'.mul_mem ha hb') (A'.mul_mem hb ha'), b * b',
          A'.mul_mem hb hb', isUnitIn_mul hbu hbu', by rw [div_add_div _ _ hbu.2.1 hbu'.2.1]⟩
      algebraMap_mem' := fun c =>
        ⟨algebraMap k K' c, A'.algebraMap_mem c, 1, A'.one_mem, isUnitIn_one B, by rw [div_one]⟩ }
  have hBS : B ≤ S := by
    rw [Algebra.adjoin_le_iff]
    rintro e (⟨r, hr, rfl⟩ | he)
    · obtain ⟨a, ha, b, hb, hbu, rfl⟩ := h.2 r hr
      refine ⟨i a, Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩), i b,
        Algebra.subset_adjoin (Or.inl ⟨b, hb, rfl⟩),
        ⟨Algebra.subset_adjoin (Or.inl ⟨b, h.1 hb, rfl⟩), by simpa using hbu.2.1, ?_⟩, by rw [map_div₀]⟩
      rw [← map_inv₀]
      exact Algebra.subset_adjoin (Or.inl ⟨b⁻¹, hbu.2.2, rfl⟩)
    · exact ⟨e, Algebra.subset_adjoin (Or.inr he), 1, A'.one_mem, isUnitIn_one B, by rw [div_one]⟩
  intro x hx
  exact hBS hx

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExtensionFixingPresentations
