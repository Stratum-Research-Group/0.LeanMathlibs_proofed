import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.VerticalBaseChangePoint
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ConicalPolyhedralComplex
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LogCoordDescent
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.OpennessOfLogCoordinates
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.CommutativeAlgebraAtLevels

open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata
universe u

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem uniformizerForm_mem_span_freeParameters (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) : L.uniformizerForm ∈ S :=
  S.algebraMap_mem (⟨L.subfieldUniformizer, L.lt.le⟩ : L.valuation.integer)

theorem uniformizerForm_ne_freeParameters (L : FunctionFieldForm g K) : L.uniformizerForm ≠ 0 := by
  intro e
  have h := congrArg L.incl e
  rw [inclusion_uniformizerForm_eq_algebraMap, map_zero] at h
  exact L.ne ((map_eq_zero _).1 h)

def logCoordinatesLocus {L : FunctionFieldForm g K} {V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : FormModel L V) : ModelSpace L.valuation L.FormField := {S | S ∈ s.𝒳 ∧ HasLogCoordinates L.uniformizerIdeal S}

end

end Desingularization.SemistableReduction.LevelIdeals
