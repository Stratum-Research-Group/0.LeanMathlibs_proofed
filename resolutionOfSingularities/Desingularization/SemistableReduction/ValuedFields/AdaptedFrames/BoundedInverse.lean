import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.SupNormBound
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame

theorem exists_hasBoundedCoeffs_inverse {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hUU : Desingularization.SemistableReduction.RegularModels.HullDynamics.unitSubgroup.{u} p) : unitAction k p := by
  intro K P _ _ _ _ _ _ v η j U _ h H σ hiso hact
  have : CompleteSpace P := GaussNormEstimates.completeSpace_of_sphericallyComplete U.big.sph
  refine ⟨BestApproximation.supNorm_le_of_isAction_of_integral_coeffs U hUU h H σ hiso hact, ?_⟩
  intro x hx
  exact BestApproximation.exists_isGoodReduction_of_isAction U hUU h H σ hiso hact x hx

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
