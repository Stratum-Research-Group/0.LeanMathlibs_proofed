import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.UnitMonomial
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainLiftsToEquivariant
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma unitMonomial_mem {R₀ : Subalgebra k K} {π₀ : Set K} (C0 : LogCoordinates R₀ π₀) {a : Fin C0.r → ℤ} (ha : a ∈ C0.Q) :
    (unitMonomial C0.e a : K) ∈ R₀ := by
  by_cases h : a = 0
  · subst h
    simp [unitMonomial_zero]
  · have h1 : (unitMonomial C0.e a : K) ∈ spanIn R₀ ({f | ∃ a ∈ C0.Q, a ≠ 0 ∧ f = ((∏ i, C0.e i ^ a i : Kˣ) : K)} ∪ Set.range C0.y) :=
      Submodule.subset_span (Or.inl ⟨a, ha, h, rfl⟩)
    rw [← C0.maxl] at h1
    exact h1.1

lemma subset_radicalIn_unitMonomial {R₀ : Subalgebra k K} {π₀ : Set K} (C0 : LogCoordinates R₀ π₀) (hπ0 : π₀ ⊆ R₀) {a : Fin C0.r → ℤ}
    (ha : a ∈ C0.Q) : π₀ ⊆ radicalIn R₀ {(unitMonomial C0.e a : K)} := by
  obtain ⟨a₀, ha₀, h2, h3⟩ := C0.bdry
  intro f hf
  have h4 : f ∈ radicalIn R₀ π₀ := subset_radicalIn hπ0 hf
  rw [h3] at h4
  refine radicalIn_subset_radicalIn_of_subset ?_ h4
  rintro _ rfl
  obtain ⟨n, hn⟩ := h2 a ha
  refine ⟨unitMonomial_mem C0 ha₀, n, ?_⟩
  change (unitMonomial C0.e a₀ : K) ^ n ∈ spanIn R₀ {(unitMonomial C0.e a : K)}
  have h5 : (unitMonomial C0.e a₀ : K) ^ n = (unitMonomial C0.e (n • a₀ - a) : K) * unitMonomial C0.e a := by
    rw [← Units.val_pow_eq_pow_val, ← unitMonomial_nsmul, ← Units.val_mul, ← unitMonomial_add, sub_add_cancel]
  rw [h5]
  exact Submodule.smul_mem (Submodule.span R₀ {(unitMonomial C0.e a : K)}) (⟨_, unitMonomial_mem C0 hn⟩ : R₀)
    (Submodule.subset_span rfl : (unitMonomial C0.e a : K) ∈ Submodule.span R₀ {(unitMonomial C0.e a : K)})

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainLiftsToEquivariant
