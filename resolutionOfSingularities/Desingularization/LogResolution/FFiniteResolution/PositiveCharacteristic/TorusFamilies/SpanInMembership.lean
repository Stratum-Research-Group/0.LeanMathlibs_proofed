import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ChainsAndGaussPoints
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.CodimensionBoundsAndStableIdeals
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BlowupChainLifting
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {x g : K} (hx : x ∈ R) (hg : g ∈ spanIn R S) :
    x * g ∈ spanIn R S := by
  have h : ((⟨x, hx⟩ : R) • g) ∈ (Submodule.span R S) := Submodule.smul_mem _ _ hg
  rw [Subalgebra.smul_def] at h
  exact h

theorem subset_spanIn {R : Subalgebra k K} {S : Set K} : S ⊆ spanIn R S := Submodule.subset_span

theorem isOpenIn_self (hVar : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) : IsOpenIn W W :=
  ⟨le_rfl, fun _ hR => hVar.pt hW hR⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BlowupChainLifting
