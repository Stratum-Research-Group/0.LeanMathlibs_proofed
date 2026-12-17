import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.BlowupChartModels
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.TiltChartModels
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.ExistenceOfChartModels
universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.exists_chartModels (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelModelsExist.{u} p := by
  intro s T Θ X J K W ν χ L γ tb Jb _ hC _ R hA _
  obtain ⟨hIW, MW, hW⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.exists_blowupChart_model T Θ X J K W ν χ L γ tb Jb hC R hA
  obtain ⟨hIY, MY, hY⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.exists_tiltChart_model T Θ X J K W ν χ L γ tb Jb hC R hA
  exact ⟨hIW, hIY, MW, MY, hW, hY⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.ExistenceOfChartModels
