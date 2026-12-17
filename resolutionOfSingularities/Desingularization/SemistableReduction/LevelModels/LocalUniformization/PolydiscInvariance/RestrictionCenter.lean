import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RestrictVariables
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RestrictPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.RestrictVariables
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isUnitIn_iff_of_dominates {S T : Subalgebra vk.integer K} (h : Dominates S T) {f : K} (hf : f ∈ T) : IsUnitIn S f ↔ IsUnitIn T f := by
  constructor
  · intro hu
    by_contra hn
    exact (h.2 ⟨hf, hn⟩).2 hu
  · intro hu
    exact ⟨h.1 hu.1, hu.2.1, h.1 hu.2.2⟩

theorem hasCenter_of_isRestriction_of_dominates {i : K →ₐ[k] K'} {z : SeminormPoint vk K'} {w : SeminormPoint vk K} (hr : IsRestriction i z w) {R' : Subalgebra vk.integer K'}
    {R : Subalgebra vk.integer K} (hzc : z.HasCenter R') (hd : Dominates (R'.comap (i.restrictScalars vk.integer)) R) : w.HasCenter R := by
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · rw [hr.1]
    exact hzc.1 (hd.1 hf)
  · have hf' : i f ∈ R' := hd.1 hf
    rw [hr.2]
    refine ⟨(hzc.2 _ hf').1, ?_⟩
    rw [(hzc.2 _ hf').2, ← GaussPointsOfCubes.isUnitIn_comap_iff, isUnitIn_iff_of_dominates hd hf]

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.RestrictVariables
