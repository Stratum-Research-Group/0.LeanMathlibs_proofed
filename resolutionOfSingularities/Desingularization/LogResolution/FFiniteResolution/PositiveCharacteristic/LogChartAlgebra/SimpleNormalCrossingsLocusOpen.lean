import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SimpleNormalCrossingsOfLogChart
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace OpennessOfLogRegularLocus
theorem isOpenIn_isSimpleNormalCrossingsAt {k K : Type u} [Field k] [Field K] [Algebra k K] (hB : SubalgebraSpecProperties k) (hGC : LogChartOnBasicOpen k)
    (hCG : LogChartPointHasLogCoord k) (hUnitExponentMemUnitFace : LogChartUnitExponentMemUnitFace k) (hSI : SncIffFreeMonoid k) (hMo : ModelProperties k) {j : ℕ} {F : TorusVarietyWithBoundary k K j}
    {W : BirationalSpace k K} (hW : F.IsNormalizedBlowup W) : IsOpenIn {R ∈ W | IsSimpleNormalCrossingsAt (pullback F.X F.π) R} W := by
  obtain ⟨-, hInv, -, ⟨hI, -, -⟩, -⟩ := hMo.var hW
  refine ⟨fun R h => h.1, fun R hR => ?_⟩
  obtain ⟨A, hA, -, hRA, hAW⟩ := hInv R hR.1
  obtain ⟨S, hSf, hSA, -, hSp⟩ := hI A hA hAW
  obtain ⟨C, hCQ⟩ := hR.2
  obtain ⟨s, hs, hu, a₀, hL⟩ := hGC K _ A R hA hRA ⟨S, hSf, hSA, hSp⟩ C
  obtain ⟨hc, hsp⟩ := hB.away_chart hA hs hu.2.1
  refine ⟨localizationAway A s, hc, by rw [hsp]; exact ⟨hRA, hu⟩, fun R0 h0 => ⟨?_, isSimpleNormalCrossingsAt_of_isLogChart hB hCG hUnitExponentMemUnitFace hSI hL hCQ h0⟩⟩
  rw [hsp] at h0
  exact hAW h0.1
end OpennessOfLogRegularLocus

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
