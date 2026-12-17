import Desingularization.SemistableReduction.SeriesFamilies.LaurentMonomialPullback
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.ChainLiftsToEquivariant
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma laurentMonomial_mem {R₀ : Subalgebra k K} {π₀ : Set K} (C0 : Desingularization.LogRegularModels.LogCoordinates R₀ π₀) {a : Fin C0.r → ℤ} (ha : a ∈ C0.Q) :
    (laurentMonomial C0.e a : K) ∈ R₀ := by
  by_cases h : a = 0
  · subst h; simp [laurentMonomial_zero]
  · have h1 : (laurentMonomial C0.e a : K) ∈ Desingularization.LogRegularModels.spanIn R₀ ({f | ∃ a ∈ C0.Q, a ≠ 0 ∧ f = ((∏ i, C0.e i ^ a i : Kˣ) : K)} ∪ Set.range C0.y) :=
      Submodule.subset_span (Or.inl ⟨a, ha, h, rfl⟩)
    rw [← C0.maxl] at h1
    exact h1.1

lemma subset_rad_laurentMonomial {R₀ : Subalgebra k K} {π₀ : Set K} (C0 : Desingularization.LogRegularModels.LogCoordinates R₀ π₀) (hπ0 : π₀ ⊆ R₀) {a : Fin C0.r → ℤ}
    (ha : a ∈ C0.Q) : π₀ ⊆ Desingularization.LogRegularModels.radical R₀ {(laurentMonomial C0.e a : K)} := by
  obtain ⟨a₀, ha₀, h2, h3⟩ := C0.bdry
  intro f hf
  have h4 : f ∈ Desingularization.LogRegularModels.radical R₀ π₀ := subset_rad_of_subset hπ0 hf
  rw [h3] at h4
  refine radical_subset_of_subset ?_ h4
  rintro _ rfl
  obtain ⟨n, hn⟩ := h2 a ha
  refine ⟨laurentMonomial_mem C0 ha₀, n, ?_⟩
  change (laurentMonomial C0.e a₀ : K) ^ n ∈ Desingularization.LogRegularModels.spanIn R₀ {(laurentMonomial C0.e a : K)}
  have h5 : (laurentMonomial C0.e a₀ : K) ^ n = (laurentMonomial C0.e (n • a₀ - a) : K) * laurentMonomial C0.e a := by
    rw [← Units.val_pow_eq_pow_val, ← laurentMonomial_nsmul, ← Units.val_mul, ← laurentMonomial_add, sub_add_cancel]
  rw [h5]
  have h6 := Submodule.smul_mem (Submodule.span R₀ {(laurentMonomial C0.e a : K)}) (⟨_, laurentMonomial_mem C0 hn⟩ : R₀)
    (Submodule.subset_span rfl : (laurentMonomial C0.e a : K) ∈ Submodule.span R₀ {(laurentMonomial C0.e a : K)})
  exact h6

end Desingularization.SemistableReduction.BallFamilies.ChainLiftsToEquivariant
