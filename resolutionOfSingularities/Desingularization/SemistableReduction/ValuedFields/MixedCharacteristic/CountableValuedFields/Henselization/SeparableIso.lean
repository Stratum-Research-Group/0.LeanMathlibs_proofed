import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ValuationProperties
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.IsometryOfSeparable
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.Valuations.HenselianIsomorphism
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationCompletionIsometry
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem iso_of_isSeparable {M : IntermediateField k Ω} (p : ℕ) [Fact p.Prime] [CharZero k]
    (h : ∀ a b : Ω, IsSeparable M a → aeval b (minpoly M a) = 0 → w b = w a) : HasIsomorphicValueGroup w M := by
  intro a b ha hb
  haveI : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  exact h a b (minpoly.irreducible ha).separable hb

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.Valuations.HenselianIsomorphism
