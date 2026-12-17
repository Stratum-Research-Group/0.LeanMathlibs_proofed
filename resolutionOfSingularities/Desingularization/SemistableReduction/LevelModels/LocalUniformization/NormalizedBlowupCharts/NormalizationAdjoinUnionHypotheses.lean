import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CellDecompositions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

def LocalRingOfNormalizationAdjoinUnion : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (S₁ S₂ : Set K) (y R₂ : Subalgebra vk.integer K),
  y ∈ spec (GlobalPrincipalization.normalization (Algebra.adjoin vk.integer S₁)) → R₂ ∈ spec (GlobalPrincipalization.normalization (Algebra.adjoin vk.integer ((y : Set K) ∪ S₂))) →
  R₂ ∈ spec (GlobalPrincipalization.normalization (Algebra.adjoin vk.integer (S₁ ∪ S₂)))

def PurelyTranscendentalAppend : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {j s : ℕ}
  (K₀ : IntermediateField k K) (χ : Fin j → K) (i : K →ₐ[k] K') (v : Fin s → K'),
  IsPurelyTranscendentalBy K₀.val χ → IsPurelyTranscendentalBy i v → IsPurelyTranscendentalBy (K₀.map i).val (Fin.append (fun a => i (χ a)) v)
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
