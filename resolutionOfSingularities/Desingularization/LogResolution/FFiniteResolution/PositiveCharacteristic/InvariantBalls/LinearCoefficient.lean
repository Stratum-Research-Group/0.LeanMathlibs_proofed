import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.BallInvariance
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.BallBoundProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PDegree
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LinearCoefficients
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def valuationSubalgebra (η : SeminormPoint k K) (hR : η.R = ⊤) : Subalgebra k K where
  carrier := {f | η.v f ≤ 1}
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at *
    rw [η.mul a (by rw [hR]; trivial) b (by rw [hR]; trivial)]
    exact mul_le_one₀ ha (η.nonneg b) hb
  one_mem' := by simp [η.one]
  add_mem' := fun {a b} ha hb => (η.add a (by rw [hR]; trivial) b (by rw [hR]; trivial)).trans (max_le ha hb)
  zero_mem' := by
    show η.v 0 ≤ 1
    rw [(η.supp 0 (by rw [hR]; trivial)).2 (fun h => h.2.1 rfl)]; exact zero_le_one
  algebraMap_mem' := η.triv

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LinearCoefficients
