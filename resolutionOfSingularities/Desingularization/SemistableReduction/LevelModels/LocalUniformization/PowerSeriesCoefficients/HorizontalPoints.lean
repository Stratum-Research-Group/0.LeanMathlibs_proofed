import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.SemistableCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped NNReal
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

def IsHorizontal (ξ : Subalgebra vk.integer K) : Prop := ∀ c : vk.integer, c ≠ 0 → IsUnitIn ξ (algebraMap vk.integer K c)

theorem isHorizontal_of_isResidueMap (ξ : Subalgebra vk.integer K) (ρ : ξ →ₐ[vk.integer] K') (h : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsResidueMap ξ ρ) :
    IsHorizontal ξ := by
  intro c hc
  by_contra hn
  have h0 := (h.2 (algebraMap vk.integer ξ c)).2 hn
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply vk.integer k K' c] at h0
  have h1 : algebraMap vk.integer k c = 0 := (map_eq_zero (algebraMap k K')).1 h0
  exact hc (Subtype.ext h1)

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
