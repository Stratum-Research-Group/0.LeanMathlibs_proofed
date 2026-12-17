import Desingularization.SemistableReduction.PolydiscInvariance.RestrictVariables
import Desingularization.SemistableReduction.PolydiscInvariance.GaussNormUnderRename
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.RestrictVariables
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isUnitIn_iff_of_dominates {S T : Subalgebra k K} (h : Desingularization.LogRegularModels.Dominates S T) {f : K} (hf : f ∈ T) : Desingularization.LogRegularModels.IsUnitIn S f ↔ Desingularization.LogRegularModels.IsUnitIn T f := by
  refine ⟨fun hu => ?_, fun hu => ⟨h.1 hu.1, hu.2.1, h.1 hu.2.2⟩⟩
  by_contra hn
  exact (h.2 ⟨hf, hn⟩).2 hu

theorem hasCenter_of_isRestriction_of_dominates {i : K →ₐ[k] K'} {z : Desingularization.LogRegularModels.SeminormPoint k K'} {w : Desingularization.LogRegularModels.SeminormPoint k K} (hr : IsRestriction i z w) {R' : Subalgebra k K'}
    {R : Subalgebra k K} (hzc : z.HasCenter R') (hd : Desingularization.LogRegularModels.Dominates (R'.comap i) R) : w.HasCenter R := by
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · rw [hr.1]
    exact hzc.1 (hd.1 hf)
  · have hf' : i f ∈ R' := hd.1 hf
    rw [hr.2]
    refine ⟨(hzc.2 _ hf').1, ?_⟩
    rw [(hzc.2 _ hf').2, ← CubeGaussPoints.isUnitIn_comap_iff, isUnitIn_iff_of_dominates hd hf]

end Desingularization.SemistableReduction.CubeTranslations.RestrictVariables
