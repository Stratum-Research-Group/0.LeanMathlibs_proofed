import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.FiniteTypeChartOfCoherent
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.CarryingPolytope
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.NormalizedMonomials
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LocalDilatation
open Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

variable {kk : Type u} [Field kk]

theorem sharpAlgebraIsToroidalPoint_of_coherent [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hB : ∀ L : DiscreteSubfield g, SpecLocalizationProperties L.valuation) (hC : ClosureIsGoodIdeal g) (hR : PreimageIntegralClosureGood g) (hQ : RankAddTrdegLe g) : SharpAlgebraIsToroidalPoint g :=
  sharpAlgebraIsToroidalPoint_of_localConditions g hB (existsCarryingPolytope_of_forall_specLocalization g hB) (polytopeAlgebraLe g) (maximalIdealGenerated g) (residueSeparable g) (existsFiniteTypeChart_of_coherent g hC hR) hQ

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
