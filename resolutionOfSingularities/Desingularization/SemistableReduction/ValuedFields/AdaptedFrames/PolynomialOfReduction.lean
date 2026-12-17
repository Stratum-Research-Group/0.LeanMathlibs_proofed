import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ActionComposition
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ReductionIdeal
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

theorem exists_polynomial_of_reduction {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hU : ofLiftedReductionData k p) (hC : countSet k p) (hCG : curveActionDataOfDeckGroup k p) (hG : groupAction k p) (hT : TensorProductStable k p)
    (hK : AffineSemistableModels.ConstantExtension k p) (hB : BallContainment k p) : AffineSemistableModels.ValueGroupCondition k p := by
  intro K P _ _ _ _ _ v η hv ht hη n n' j m T F Δ ho hc hw
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  obtain ⟨U, ⟨hF⟩, hA, hCnt⟩ := unitSet_spec hU hC hT hK hB T F hv ht hη ho hc
  obtain ⟨J, hJ, hJw⟩ := TotalDegreeReduction.exists_ideal U T.toReductionSetting F Δ hF hw
  exact hG K P v η j U hη hv ht (hCG K P v η j U hη hCnt hA J hJ hJw)

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
