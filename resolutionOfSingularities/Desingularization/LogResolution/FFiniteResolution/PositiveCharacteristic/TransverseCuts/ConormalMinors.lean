import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ConormalGenerationByMinors
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RestrictionToStratumClosure
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.MinorsIdealIsStable
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem spanIn_subset_of_subset {S : Subalgebra k K'} {X : Set K'} (hX : X ⊆ S) : spanIn S X ⊆ S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hX hx
  | zero => exact S.zero_mem
  | add x x' _ _ h h' => exact S.add_mem h h'
  | smul s x _ h => rw [Subalgebra.smul_def]; exact S.mul_mem s.2 h

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.MinorsIdealIsStable
