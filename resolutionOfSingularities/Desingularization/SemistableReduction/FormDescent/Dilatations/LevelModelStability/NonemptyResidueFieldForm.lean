import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueFieldLift
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.NormalizationForms
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.NormalizedBlowupFunctionField
import Mathlib
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.SemistableRefinement
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open scoped BigOperators NNReal

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

universe u

theorem eventuallyNonemptyResidueFieldForm_of_fieldFormOfResidueQuotient {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb]
    (hX : FieldFormExists.{u}) (hQ : FieldFormOfResidueQuotient.{u}) : EventuallyNonemptyResidueFieldForm g := by
  intro A ξ c D a₁ hin
  obtain ⟨L₁, hL₁⟩ :=
    eventually_exists_residueFieldForm g hQ (nonempty_functionFieldForm hX (isFunctionField_of_equivariantVariety A.F)) A.F.var hin.mem D.res.res
  refine ⟨L₁, fun L hL Rd => ?_⟩
  obtain ⟨LT, hE, hr⟩ := hL₁ L hL
  obtain ⟨h1, h2, h3⟩ := residueFieldLift_isForm_of_range_eq D.res.res L Rd.res LT hE hr
  exact ⟨⟨residueFieldLift D.res.res L Rd.res, residueFieldLift_residue_apply D.res.res L Rd.res,
    residueFieldLift_algebraMap D.res.res L Rd.res, h1, h2, h3⟩⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
