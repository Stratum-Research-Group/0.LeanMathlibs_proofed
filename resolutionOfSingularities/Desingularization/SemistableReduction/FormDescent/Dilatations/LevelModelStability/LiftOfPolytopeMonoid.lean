import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PolytopeMonoidLift
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ScaledExponent
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueImage
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.UnitsAndRadicals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LogSmoothChart
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
universe u

theorem existsLiftOfPolytopeMonoid_of_polytopeMonoidFG {kk : Type u} [Field kk] (g : RankOneBase kk) (hG : PolytopeMonoidFG g) : ExistsLiftOfPolytopeMonoid g := by
  intro L₀ r m t hm
  obtain ⟨G, hG1, hG2⟩ := hG L₀ r m t hm
  have hpi0 : L₀.subfieldUniformizer ≠ 0 := fun h => L₀.ne (congrArg Subtype.val h)
  obtain ⟨N, hN⟩ := BlowupCharts.ScaledExponents.exists_units_lift_monomialTerm_mem (vk := L₀.valuation) L₀.subfieldUniformizer hpi0 (le_of_lt L₀.lt) (polytopeMonoid L₀ t)
    (BlowupCharts.ScaledExponents.mul_mem_polytopeMonoid L₀ t) (BlowupCharts.ScaledExponents.mk_zero_mem_polytopeMonoid L₀ t)
    (BlowupCharts.ScaledExponents.exists_pow_uniformizer_mul_mem_polytopeMonoid L₀ t) (BlowupCharts.ScaledExponents.exists_valuation_pow_uniformizer_mul_le_one L₀) G hG1 hG2
  exact ⟨N, fun Ks ResField _ _ _ _ eb ξ B A' ρ => hN Ks ResField eb ξ B A' ρ⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
