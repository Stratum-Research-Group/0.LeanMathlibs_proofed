import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialHullInChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RestrictedExponent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace MonomialHullDomination
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull
universe u

theorem mem_spanIn_of_le {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R ξ : Subalgebra k K} (h : R ≤ ξ) {S : Set K}
    {x : K} (hx : x ∈ spanIn R S) : x ∈ spanIn ξ S := by
  change x ∈ Submodule.span R S at hx
  change x ∈ Submodule.span ξ S
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y y' _ _ hy hy' => exact Submodule.add_mem _ hy hy'
  | smul a y _ hy =>
    have h' := (Submodule.span ξ S).smul_mem (⟨(a : K), h a.2⟩ : ξ) hy
    rw [Subalgebra.smul_def] at h' ⊢
    exact h'

end MonomialHullDomination
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
