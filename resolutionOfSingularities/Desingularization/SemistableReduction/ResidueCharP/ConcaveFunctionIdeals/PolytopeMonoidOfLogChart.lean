import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.StratumDescent
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.CellChart

open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.LevelSubrings Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem range_restrictSet_mono {L L' : FunctionFieldForm g K} (hLL' : L ≤ L') {z : K} (hz : z ∈ Set.range L.incl) :
    z ∈ Set.range L'.incl := by
  obtain ⟨w, rfl⟩ := hz
  have h1 : L.incl w ∈ L.incl.fieldRange := RingHom.mem_fieldRange.2 ⟨w, rfl⟩
  obtain ⟨w', hw'⟩ := RingHom.mem_fieldRange.1 (hLL'.2 h1)
  exact ⟨w', hw'⟩

end
end Desingularization.SemistableReduction.LevelIdeals
