import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LevelFormData
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ConormalMinors
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.ResidueFormContainment
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.PrincipalMinorIdealAtHorizontalPoints
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.PrincipalMinorIdealAtVerticalPoints
import Desingularization.SemistableReduction.FormDescent.DiscreteSubfields.DiscreteSubfieldLevels
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.RestrictSubalgebraLiesOver
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LevelFormData
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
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
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.EtaleHorizontalCut
open scoped BigOperators NNReal

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

universe u

theorem eventuallyPrincipalMinorsIdealOnForm_of_isNoetherianRing_point {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (hd : FieldFormsDirected.{u}) (hP : FormModelVerticalPointsBijective.{u})
    (hRF : EventuallyResidueSpaceEqForm g) (hCut : EventuallyEtaleHorizontalCutAtLevel g) (oV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE) (lV : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation)
    (hNo : ∀ (L : DiscreteSubfield g) (K' : Type u) [Field K'] [Algebra L.E K'] (S : Subalgebra L.valuation.integer K'), Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint S → IsNoetherianRing S)
    (h6k : KernelHasForm.{u}) (h6c : FractionalColonHasForm.{u}) (hPrincipalDescentAtLocalForm : PrincipalDescentAtLocalForm.{u}) : EventuallyPrincipalMinorsIdealOnForm g :=
  eventuallyPrincipalMinorsIdealOnForm_of_vertical_horizontal g hd hP (residueFormEventuallyContains_of_fieldFormsDirected g hd) hRF hCut (principalMinorIdealAtVerticalPoints_of_isNoetherianRing_point g oV lV hNo h6k h6c hPrincipalDescentAtLocalForm) (principalMinorIdealAtHorizontalPoints_of_varietyProperties g lV)

theorem eventuallyPrincipalMinorsIdealOnForm_of_noetherianCharts {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (hd : FieldFormsDirected.{u}) (hP : FormModelVerticalPointsBijective.{u})
    (hRF : EventuallyResidueSpaceEqForm g) (hCut : EventuallyEtaleHorizontalCutAtLevel g) (oV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE) (lV : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation)
    (hN : IsNoetherianRingChartsAtLevels.{u}) (h6k : KernelHasForm.{u}) (h6c : FractionalColonHasForm.{u}) (hPrincipalDescentAtLocalForm : PrincipalDescentAtLocalForm.{u}) : EventuallyPrincipalMinorsIdealOnForm g :=
  eventuallyPrincipalMinorsIdealOnForm_of_isNoetherianRing_point g hd hP hRF hCut oV lV (fun L K' _ _ S hS => hN kk g g.E₀ L K' S (Or.inr hS)) h6k h6c hPrincipalDescentAtLocalForm

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
