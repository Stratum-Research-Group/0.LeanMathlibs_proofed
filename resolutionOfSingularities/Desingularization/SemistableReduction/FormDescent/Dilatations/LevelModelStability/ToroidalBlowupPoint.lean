import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LocalBlowupToroidal
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.FiniteTypeChartOfCoherent
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.CarryingPolytope
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.NormalizedMonomials
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.ToroidalBlowupPointOfStableBoundary
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.MonomialIdealGenerators
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.DilatationReduction
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LogChartTerms
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LocallyGoodNormalizedBlowup
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.GroundResidueMap
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersOverIntegers
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.LevelPropertiesAtEveryLevel
open Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation
open Desingularization.SemistableReduction.LevelIdeals.Dilatation
variable {kk : Type u} [Field kk]

theorem blowupPointIsToroidal [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hB : ∀ L : DiscreteSubfield g, SpecLocalizationProperties L.valuation) (hV : ∀ L : DiscreteSubfield g, VarietyProperties L.valuation) (hN : NormalizedBlowupAtEveryLevel g)
    (hO : IsGoodIdealClosedUnderOps g) (hC : ClosureIsGoodIdeal g) (hH : MonomialIdealsCoherentStable g) (hR : PreimageIntegralClosureGood g) : BlowupPointIsToroidal g :=
  blowupPointIsToroidal_of_stableBoundaryPowMul g hB hV hN hO hC hH hR (stableBoundaryPowMulIntegralClosure kk)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation
