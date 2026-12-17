import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtBoundaryPrime
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialHull
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Submodule Classical
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnitIn_of_le {R S : Subalgebra k K} (h : R ≤ S) {u : K} (hu : IsUnitIn R u) : IsUnitIn S u :=
  ⟨h hu.1, hu.2.1, h hu.2.2⟩

theorem spanIn_subset_nonUnitsIn (hB : ChartAxioms k) [FaithfulSMul k K] {R : Subalgebra k K} (hR : IsLocalSubalgebra R) :
    ∀ T : Set K, T ⊆ nonUnitsIn R → spanIn R T ⊆ nonUnitsIn R :=
  fun T hT => (spanIn_mono hT).trans (hB.nonU_add hR).subset

def stratumIdeal (A' R : Subalgebra k K) (hAR : A' ≤ R) {r : ℕ} (x : Fin r → K) (S : Set (Fin r)) : Ideal A' where
  carrier := {b | (b : K) ∈ boundaryStratumIdeal R x S}
  add_mem' := fun ha hb => add_mem_spanIn ha hb
  zero_mem' := zero_mem_spanIn _ _
  smul_mem' := fun c _ h => by
    show ((c : K) * _) ∈ boundaryStratumIdeal R x S
    exact mul_mem_spanIn (hAR c.2) h

theorem stratumIdeal_isPrime {A' R : Subalgebra k K} (hAR : A' ≤ R) {r : ℕ} {x : Fin r → K} {S : Set (Fin r)}
    (h1 : (1 : K) ∉ boundaryStratumIdeal R x S)
    (hp : ∀ f ∈ R, ∀ g ∈ R, f * g ∈ boundaryStratumIdeal R x S → f ∈ boundaryStratumIdeal R x S ∨ g ∈ boundaryStratumIdeal R x S) :
    (stratumIdeal A' R hAR x S).IsPrime := by
  refine ⟨fun htop => h1 ?_, fun {a b} hab => hp a (hAR a.2) b (hAR b.2) hab⟩
  have : (1 : A') ∈ stratumIdeal A' R hAR x S := by rw [htop]; trivial
  exact this

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull
