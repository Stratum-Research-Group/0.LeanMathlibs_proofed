import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.SncOfEtaleLogChart
open scoped BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra
universe u

namespace GoodLocus
theorem isOpenIn_snc_locus {k K : Type u} [Field k] [Field K] [Algebra k K] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hGC : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k)
    (hCG : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartPointHasLogCoord k) (hUnitExpMemUnitFaceGroup : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.UnitMonomialExponentMemUnitFaceGroup k) (hSI : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncIffMonoidFree k) (hMo : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupModelProperties k) {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j}
    {W : Desingularization.LogRegularModels.Model k K} (hW : F.IsNormalizedBlowupModel W) : Desingularization.LogRegularModels.IsOpenSubspace {R ∈ W | IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback F.X F.π) R} W := by
  obtain ⟨-, hInv, -, ⟨hI, -, -⟩, -⟩ := hMo.var hW
  refine ⟨fun R h => h.1, fun R hR => ?_⟩
  obtain ⟨A, hA, -, hRA, hAW⟩ := hInv R hR.1
  obtain ⟨S, hSf, hSA, -, hSp⟩ := hI A hA hAW
  obtain ⟨C, hCQ⟩ := hR.2
  obtain ⟨s, hs, hu, a₀, hL⟩ := hGC K _ A R hA hRA ⟨S, hSf, hSA, hSp⟩ C
  obtain ⟨hc, hsp⟩ := hB.away_chart hA hs hu.2.1
  refine ⟨Desingularization.SemistableReduction.BirationalAlgebra.away A s, hc, by rw [hsp]; exact ⟨hRA, hu⟩, fun R0 h0 => ⟨?_, Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.GoodLocus.snc_of_isEtaleLogChart_of_mem_spec hB hCG hUnitExpMemUnitFaceGroup hSI hL hCQ h0⟩⟩
  rw [hsp] at h0
  exact hAW h0.1
end GoodLocus

end Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts
