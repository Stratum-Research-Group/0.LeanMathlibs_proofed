import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.ModelAgreement
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.NormalizedBlowupCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.UniformizerUnits
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.BlowupChartPoints
universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.chartModelPoints_blowupChart (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.BaseModelPointsExist.{u} p := by
  intro s T Θ X J K W ν χ L γ tb Jb _ hCH _ R _ _ MW MY hA hRT hMT
  obtain ⟨-, -, -, hWin, hNBl, hSL, -, -⟩ := hCH
  obtain ⟨eW, eY, Kb, tf, tbf, heW, -, -, -, hFX, -, htf, -, hI, -, -⟩ := hRT
  have hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.BlowupChartModelAgrees ν R MW := hMT.1
  refine ⟨fun w => ⟨?_, ?_⟩, fun w => ?_⟩
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.normalizedBlowup_condition X K ν χ R MW hNBl hWin.2.1 hSL.2.1 hSL.2.2.1 hA hT eW heW tf htf hI w
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.pullback_eq_span_uniformizer ν R MW hT hA hFX w
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.isUnitIn_uniformizer_iff_not_mem_divisor X ν χ R MW hT hSL.2.2.2.2.1 w

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.BlowupChartPoints
