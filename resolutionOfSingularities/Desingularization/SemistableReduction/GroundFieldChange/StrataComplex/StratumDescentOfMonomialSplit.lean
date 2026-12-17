import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.StratumDescent
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.StratumDescentOfGoodLevel

open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem stratumDescent_of_uniformizerPrime_of_monomialSplit (hLv : LevelDescentHypotheses.{u}) (hCD : LogCoordDescendsToLevel.{u}) [IsAlgClosed kk] [CharZero kk] [CharZero g.Eb] (h : PropertiesAtAllLevels g) (L : FunctionFieldForm g K)
    (R : Subalgebra g.vE.integer K) (hF : IsFunctionField g K) (hV : IsVertical g R) (hP : IsPointDefinedOverForm L R) (hGL : HasLogCoordOfLevel L R)
    (hpt : IsPoint (L.restrictSubalgebra R)) (hPP : LevelStratumIdealIsPrime L R) (hOM : NonUnitMonomialMemSpan L R) : StratumDescends L R := by
  obtain ⟨C, he, hy, hW, ht⟩ := hGL
  obtain ⟨C', -⟩ := hCD kk g K L R hF hV hP C he hy hW ht
  have hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := ⟨_, C.maxl.symm⟩
  exact stratumDescends_of_hasLogCoordinates hLv L hV hP hPP hOM hI (isGoodModel_spec_restrictSubalgebra h L _ hpt C' (units_stratum_restrictSubalgebra L R hPP).1)

end
end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
