import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.GoodDiscreteSubfieldOnChart
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.CoordinateLift
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.IdealCoherence

open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem goodLevel_of_isLogChart [IsAlgClosed kk] [CharZero kk] [CharZero g.Eb] (hLib : PropertiesAtAllLevels g) (L : FunctionFieldForm g K) (hF : IsFunctionField g K)
    {r c d : ℕ} (A : Subalgebra L.valuation.integer L.FormField) (e : Fin r → L.FormFieldˣ) (Q : Set (L.E × (Fin r → ℤ))) (y : Fin c → L.FormField) (W : Fin d → L.FormField)
    (a₀ : L.E × (Fin r → ℤ)) (hLC : IsLogChart L.uniformizerIdeal A e Q y W a₀)
    (R' : Subalgebra g.vE.integer K) (hV : IsVertical g R') (hP : IsPointDefinedOverForm L R')
    (hI : ∃ M : Submodule R' K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R') (hS : L.restrictSubalgebra R' ∈ spec A) : HasLogCoordOfLevel L R' := by
  obtain ⟨C', -⟩ := LogChartAxioms.pointsOfLogChartGood L.valuation (hLib.openE L.toDiscreteSubfieldOver) (hLib.inf L.toDiscreteSubfieldOver) L.FormField L.uniformizerIdeal A _ _ _ e Q y W a₀ hLC _ hS
  obtain ⟨C, hC⟩ := coordinateLift kk g K L R' hF hV hP hI C' (numVertices_pos L R' hV C')
  exact good_discreteSubfield_of_subfield_eq L C C' hC

end
end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
