import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.UniformizationStates.PerfectClosureApproximation
import Desingularization.LogResolution.UniformizationStates.RadicalApproximation
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
open Desingularization.LogResolution.AlgClosedValuedFields.FrobeniusPowerImage

theorem almostInvariantNearPerfectClosure_of_isometricEmbeddingExtends {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hA1 : ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0),
      Henselization.IsTrivialOn k Ω w → LocalMonomialization.PowerApproximationOfStableDiscs k Ω w p)
    (hU : IsometricEmbeddingExtends.{u}) : AlmostInvariantNearPerfectClosure k p :=
  almostInvariantNearPerfectClosure_of_powerApproximationOfStableDiscs hA1 hU

end Desingularization.LogResolution.AlgClosedValuedFields
