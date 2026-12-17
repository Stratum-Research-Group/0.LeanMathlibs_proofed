import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.DerivationLifting.FlowStartDataMap
import Desingularization.SemistableReduction.PthRootSeries.TangentSetting
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedSeriesTransport

theorem startPointBaseChange_of_charP {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    StartPointBaseChange k p := by
  intro K P _ _ _ _ _ v η n t s j hj hη hF hsj Y W Z E'
  exact ⟨flowStartDataMap Z E', AlgEquiv.refl, fun x => rfl, fun x => rfl, fun g => rfl⟩

end Desingularization.SemistableReduction.ArtinSchreierDiscs
