import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.RestrictVars
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.RestrictPoint
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.VariableRestriction
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isUnitIn_iff_of_dominates {S T : Subalgebra k K} (h : Dominates S T) {f : K} (hf : f ∈ T) : IsUnitIn S f ↔ IsUnitIn T f := by
  constructor
  · intro hu
    by_contra hn
    exact (h.2 ⟨hf, hn⟩).2 hu
  · intro hu
    exact ⟨h.1 hu.1, hu.2.1, h.1 hu.2.2⟩

theorem hasCenter_of_isRestriction_of_dominates {i : K →ₐ[k] K'} {z : SeminormPoint k K'} {w : SeminormPoint k K} (hr : IsRestriction i z w) {R' : Subalgebra k K'}
    {R : Subalgebra k K} (hzc : z.HasCenterOn R') (hd : Dominates (R'.comap i) R) : w.HasCenterOn R := by
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · rw [hr.1]
    exact hzc.1 (hd.1 hf)
  · have hf' : i f ∈ R' := hd.1 hf
    rw [hr.2]
    refine ⟨(hzc.2 _ hf').1, ?_⟩
    rw [(hzc.2 _ hf').2, ← GaussPointsOfCubes.isUnitIn_comap_iff, isUnitIn_iff_of_dominates hd hf]

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.VariableRestriction
