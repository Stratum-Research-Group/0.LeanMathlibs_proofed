import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.ToricChartNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleProperties
import Mathlib.RingTheory.GradedAlgebra.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.EtaleLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.MonomialGenerator
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Mathlib
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AwayPullbackSpan
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SpecOfAwayChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StructureOfStrictNormalCrossings
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']

theorem isLocalSubalgebra_comapBase {R : Subalgebra k K'} (h : IsLocalSubalgebra R) : IsLocalSubalgebra (comapBase (K := K) R) := by
  intro x hx
  have hx' : algebraMap K K' x ∈ R := hx
  have hU : ∀ y : K, IsUnitIn R (algebraMap K K' y) → IsUnitIn (comapBase (K := K) R) y := fun y hy =>
    ⟨hy.1, fun h0 => hy.2.1 (by rw [h0, map_zero]), by
      show algebraMap K K' y⁻¹ ∈ R; rw [map_inv₀]; exact hy.2.2⟩
  rcases h _ hx' with h1 | h1
  · exact Or.inl (hU x h1)
  · exact Or.inr (hU (1 - x) (by rw [map_sub, map_one]; exact h1))

theorem one_mem_spanIn_of_isUnitIn {R : Subalgebra k K} {u : K} (hu : IsUnitIn R u) : (1 : K) ∈ spanIn R {u} := by
  have := mul_mem_spanIn hu.2.2 (subset_spanIn (Set.mem_singleton u) : u ∈ spanIn R {u})
  rwa [inv_mul_cancel₀ hu.2.1] at this

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime
