import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ResidueTranscendenceBasis
import Mathlib
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsHomogeneousLogCoord
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization IsLocalRing
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem image_coe_preimage_of_subset (R : Subalgebra vk.integer K) (S : Set K) (hS : S ⊆ R) :
    ((↑) : R → K) '' {x : R | (x : K) ∈ S} = S := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro hx
    exact ⟨⟨x, hS hx⟩, hx, rfl⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsHomogeneousLogCoord
