import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SncBoundaryEquations
open scoped BigOperators
open IsLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace LogRegularLocus
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem spanIn_spanIn (R : Subalgebra k K) (X : Set K) : spanIn R (spanIn R X) = spanIn R X := by
  unfold spanIn; rw [Submodule.span_eq]

theorem mem_radicalIn_of_pow_mem {R : Subalgebra k K} {g f : K} {n : ℕ} (hf : f ∈ R) (h : f ^ n ∈ radicalIn R {g}) :
    f ∈ radicalIn R {g} := by
  obtain ⟨-, m, hm⟩ := h
  exact ⟨hf, n * m, by rw [pow_mul]; exact hm⟩

theorem radicalIn_spanIn_eq_of_pow_mem {R : Subalgebra k K} {S : Set K} {g : K} (hg : g ∈ R) (h1 : S ⊆ radicalIn R {g})
    (h2 : ∃ n : ℕ, g ^ n ∈ spanIn R S) : radicalIn R (spanIn R S) = radicalIn R {g} := by
  ext f
  constructor
  · rintro ⟨hf, n, hn⟩
    rw [spanIn_spanIn] at hn
    exact mem_radicalIn_of_pow_mem hf (spanIn_subset_radicalIn_singleton (⟨g, hg⟩ : R) h1 hn)
  · rintro ⟨hf, m, hm⟩
    obtain ⟨n, hn⟩ := h2
    refine ⟨hf, m * n, ?_⟩
    rw [spanIn_spanIn]
    unfold spanIn at hm hn ⊢
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hm
    obtain ⟨a, ha⟩ := hm
    have e : f ^ (m * n) = (a ^ n : R) • g ^ n := by
      rw [pow_mul, ← ha, Subalgebra.smul_def, Subalgebra.smul_def]; simp [mul_pow]
    rw [e]; exact Submodule.smul_mem _ _ hn

end LogRegularLocus

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
