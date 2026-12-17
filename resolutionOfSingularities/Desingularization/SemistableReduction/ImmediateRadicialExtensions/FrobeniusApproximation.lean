import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.RelativePerfectClosure
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.RadicialApproximation
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields
open Desingularization.SemistableReduction.AlgClosedValuedFields.IsometryExtension

theorem almostInvariantNearPerfectClosure_of_frobeniusApprox {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hA1 : ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0),
      ImmediateExtensions.IsTrivialOnBase k Ω w → LocalMonomialization.FrobeniusApproxOfStableDiscs k Ω w p)
    (hU : IsometryExtensionProperty.{u}) : AlmostInvariantNearPerfectClosure k p :=
  almostInvariantNearPerfectClosure_of_isometryExtension hA1 hU

end Desingularization.SemistableReduction.AlgClosedValuedFields
