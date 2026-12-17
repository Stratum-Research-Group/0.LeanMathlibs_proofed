import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.PolydiscSubstitutions.ExtensionMap
import Desingularization.LogResolution.ContractionFlows.GoodFiberSystems
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesIsometricMap

theorem existsTaylorChartBaseChange_of_charP {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    ExistsTaylorChartBaseChange k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hF hsj Y _ _ _ W Z E'
  exact ⟨mapExtension Z E', AlgEquiv.refl, fun x => rfl, fun x => rfl, fun g => rfl⟩

end Desingularization.LogResolution.ArtinSchreierFlows
