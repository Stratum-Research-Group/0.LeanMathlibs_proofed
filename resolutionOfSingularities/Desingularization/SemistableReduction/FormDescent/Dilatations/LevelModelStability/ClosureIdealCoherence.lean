import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ClosureOfGoodIdeal
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.GoodIdeal
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.ClosureIdealCoherence
import Mathlib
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
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.LevelPropertiesAtEveryLevel
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
variable {kk : Type u} [Field kk]

section
variable {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K}

theorem isCoherentIdealSheaf_closureIdeal_of_subset_levelModel (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) {L : FunctionFieldForm g A.K} {𝔰 : IdealSheaf L.valuation L.FormField} {Y : ModelSpace L.valuation L.FormField} {ξ : Subalgebra L.valuation.integer L.FormField}
    (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts L.valuation L.FormField) (hL : IsAdmissibleLevel A L) (hs : DefinesLevelModel A L 𝔰) (hY : Y ⊆ levelModel A L 𝔰) (hξ : ξ ∈ Y) (hV : IsInClosedFiber L ξ) :
    IsCoherentIdealSheaf Y (closureIdeal ξ) := by
  have hW : IsSeparatedVariety (levelModel A L 𝔰) := (hN.var hL.var hs.idl).1
  have h := isCoherentIdealSheaf_closureIdeal_over_subfield L.toDiscreteSubfieldOver hW (hY hξ) (ne_top_of_vertical hV)
  exact fun B hB hsub => h B hB (hsub.trans hY)
end

theorem closureIsGoodIdeal_of_normalizedBlowupAtEveryLevel (g : RankOneBase kk) (hNL : NormalizedBlowupAtEveryLevel g) : ClosureIsGoodIdeal g := by
  intro A L 𝔰 G Y ξ φ h
  exact ⟨isCoherentIdealSheaf_closureIdeal_of_subset_levelModel A (hNL L) h.ok h.mod h.op.1 h.memY h.str.1,
    ⟨1, fun S _ => by rw [pow_one]; exact uniformizerForm_mem_cl_of_vertical h.str.1 S⟩, h.cl⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
