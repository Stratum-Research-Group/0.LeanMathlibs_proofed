import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.TangentComparison
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.SubstitutionGroup
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

theorem exists_coordinate_change {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hVC : HullDynamics.valuationCompatibleFiber k p) (hFV : HullDynamics.fiberVolume k p) (hFH : HullDynamics.fiberHom k) : tangentComparison k p := by
  intro K P _ _ _ _ _ v η hV _ _ n t j hj hP ht
  have : Algebra.EssFiniteType k K := hV.1
  refine ⟨?_, ?_⟩
  · intro S S' hM
    exact TangentComparison.exists_inverse_subst hVC hFH η t j hj hP ht S S' hM
  · intro S a ha
    exact TangentComparison.inverse_subst_unique hVC hFV hFH η t j hj hP ht S a ha

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
