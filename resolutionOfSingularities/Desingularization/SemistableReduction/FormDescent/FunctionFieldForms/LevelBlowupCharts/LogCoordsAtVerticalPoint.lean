import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LogCoordinateDefs
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinateDescent
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.TaylorStableIdeals
import Mathlib
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.SemistableRefinement
import Desingularization.SemistableReduction.FormDescent.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.GroundResidueMap
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersOverIntegers
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open scoped NNReal
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

def ExistsFormContainingLogCoordsAtVerticalPoint : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K]
    (R : Subalgebra g.vE.integer K) (πR : Set K), Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint R → IsVertical g R → ∀ (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR) (f : K),
    ∃ L : FunctionFieldForm g K, f ∈ Set.range L.incl ∧ IsPointDefinedOverForm L R ∧ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint (L.restrictSubalgebra R) ∧ (∀ i, (C.e i : K) ∈ Set.range L.incl) ∧
      (∀ i, C.y i ∈ Set.range L.incl) ∧ (∀ i, C.W i ∈ Set.range L.incl) ∧ ∀ s i, (C.t s i : g.Eb) ∈ L.E

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
