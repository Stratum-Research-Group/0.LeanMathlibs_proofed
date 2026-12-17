import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FiniteAdjoinSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsInvariantUnramifiedChart
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'} {M : ℕ} {g : K} {R' : Subalgebra vk.integer K'}

theorem inj (i : K →ₐ[k] K') : Function.Injective i := fun _ _ h => i.toRingHom.injective h

noncomputable def characterBelow (D : HomogeneousLogCoordinates i μ M g R') (x : D.wt.ker) : K :=
  Classical.choose (D.hwt (x : ExponentLattice D.r D.c))

theorem apply_characterBelow (D : HomogeneousLogCoordinates i μ M g R') (x : D.wt.ker) : i (characterBelow D x) = D.χ x := by
  have h : D.χ x = i (characterBelow D x) * μ ^ D.wt (x : ExponentLattice D.r D.c) :=
    Classical.choose_spec (D.hwt (x : ExponentLattice D.r D.c))
  have hx : D.wt (x : ExponentLattice D.r D.c) = 0 := x.2
  rw [hx, zpow_zero, mul_one] at h
  exact h.symm

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsInvariantUnramifiedChart
