import Desingularization.SemistableReduction.ResidueCharP.Dilatations.VerticalDilatation
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullAndRankOneHypotheses
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
variable {kk : Type u} [Field kk]

theorem levelPointsAreLocal (g : RankOneBase kk) : LevelPointsAreLocal g := by
  intro K _ _ L X' Y hY S hS
  obtain ⟨A, -, hSA, -⟩ := hY.2 S hS
  exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheaves.isLocalSubalgebra_of_mem_spec (specLocalization_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver)) hSA

end Desingularization.SemistableReduction.LevelIdeals
