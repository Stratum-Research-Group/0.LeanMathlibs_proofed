import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussPointChains
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.StableSncRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToBlowup
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem mul_mem_span {R : Subalgebra vk.integer K} {S : Set K} {x g : K} (hx : x ∈ R) (hg : g ∈ span R S) :
    x * g ∈ span R S := by
  have : ((⟨x, hx⟩ : R) • g) ∈ (Submodule.span R S) := Submodule.smul_mem _ _ hg
  rw [Subalgebra.smul_def] at this
  exact this

theorem subset_span {R : Subalgebra vk.integer K} {S : Set K} : S ⊆ span R S := Submodule.subset_span

theorem isOpenSubspace_self (hVar : VarietyProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) : IsOpenSubspace W W :=
  ⟨le_rfl, fun _ hR => hVar.pt hW hR⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToBlowup
