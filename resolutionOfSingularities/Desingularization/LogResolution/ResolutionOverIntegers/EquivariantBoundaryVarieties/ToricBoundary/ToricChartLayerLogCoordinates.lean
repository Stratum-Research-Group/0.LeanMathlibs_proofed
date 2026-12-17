import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.UnitMonomialArithmetic
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialMembership
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SncPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem exists_unitMonomial_eq_isUnitIn_mul_of_radicalIn_subset {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) {r : ℕ} (e : Fin r → Kˣ)
    (Q : AddSubmonoid (Fin r → ℤ)) (a₀ : Fin r → ℤ) (hmem : ∀ a ∈ Q, unitMonomial e a ∈ R)
    (hord : ∀ a ∈ Q, ∃ n : ℕ, n • a₀ - a ∈ Q) (hπ : πR ⊆ radicalIn R {unitMonomial e a₀}) :
    ∀ a ∈ Q, ∃ b ∈ C.Q, ∃ u, IsUnitIn R u ∧ unitMonomial e a = u * unitMonomial C.e b := by
  intro a ha
  obtain ⟨n, hn⟩ := hord a ha
  have hsub : radicalIn R {unitMonomial e a₀} ⊆ radicalIn R {unitMonomial e a} := by
    rintro f ⟨hf, m, hm⟩
    obtain ⟨s, hs, hfs⟩ := (MinimalExponents.mem_spanIn_singleton_iff (R := R)).1 hm
    refine ⟨hf, m * n, (MinimalExponents.mem_spanIn_singleton_iff (R := R)).2 ⟨s ^ n * unitMonomial e (n • a₀ - a),
      R.mul_mem (R.pow_mem hs n) (hmem _ hn), ?_⟩⟩
    rw [pow_mul, hfs, mul_pow, ← unitMonomial_nsmul, mul_assoc, ← unitMonomial_add, sub_add_cancel]
  exact C.mono (unitMonomial e a) (hmem a ha) (unitMonomial_ne_zero e a) (fun x hx => hsub (hπ hx))

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood
