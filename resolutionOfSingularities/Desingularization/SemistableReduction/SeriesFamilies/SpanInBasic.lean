import Desingularization.SemistableReduction.SeriesFamilies.PresentationChains
import Desingularization.SemistableReduction.GlobalPresentations.StableRefinement
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.BlowupLifts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {x g : K} (hx : x ∈ R) (hg : g ∈ Desingularization.LogRegularModels.spanIn R S) :
    x * g ∈ Desingularization.LogRegularModels.spanIn R S := by
  have h : ((⟨x, hx⟩ : R) • g) ∈ (Submodule.span R S) := Submodule.smul_mem _ _ hg
  rw [Subalgebra.smul_def] at h
  exact h

theorem subset_spanIn {R : Subalgebra k K} {S : Set K} : S ⊆ Desingularization.LogRegularModels.spanIn R S :=
  Submodule.subset_span

theorem isOpenIn_self (hVar : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) : Desingularization.LogRegularModels.IsOpenSubspace W W :=
  ⟨le_rfl, fun _ hR => hVar.pt hW hR⟩

end
end Desingularization.SemistableReduction.BallFamilies.BlowupLifts
