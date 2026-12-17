import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.InitialDataBaseChange
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ReductionSetting
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.UniversalSplitting.BaseChangePullback

theorem exists_semistableCoordinates {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    initialDataBaseChange k p := by
  intro K P _ _ _ _ _ v η n t s j hj hη hF hsj Y W Z E'
  exact ⟨Desingularization.SemistableReduction.RegularModels.UniversalSplitting.BaseChangePullback.initialDataBaseChange Z E', AlgEquiv.refl, fun x => rfl, fun x => rfl, fun g => rfl⟩

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting
