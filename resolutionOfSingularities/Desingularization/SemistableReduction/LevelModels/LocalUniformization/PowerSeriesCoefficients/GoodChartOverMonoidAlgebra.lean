import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SplitTorificMonoid
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

def UnramifiedOverMonoidAlgebraIsGoodChart : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Λ : Type} [AddCommGroup Λ] (χ : Λ → K) (Q' : Set (k × Λ)) (a₀ : k × Λ)
    {d : ℕ} (W : Fin d → K) (A : Subalgebra vk.integer K), IsIndependentCharacterSystem vk χ W → IsSplitWithFreeConstants vk Q' a₀ → A.FG → IsFractionSubalgebra A → IsUnramifiedOver (monomialSubalgebra vk χ Q' W) A →
  GlobalPrincipalization.IsAffineChart A ∧ ∀ R ∈ spec A, ∀ π : IdealSheaf vk K, radical R (π R) = radical R {term χ a₀} → HasLogCoordinates π R

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
