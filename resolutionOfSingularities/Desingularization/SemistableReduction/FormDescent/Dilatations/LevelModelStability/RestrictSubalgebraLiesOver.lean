import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ConormalMinors
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.IdealDefinedOverForm
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LevelFormData
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open scoped BigOperators NNReal

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.RestrictionLiesOver

open Desingularization.SemistableReduction.LevelIdeals.FormSpace
open Desingularization.SemistableReduction.LevelSubrings

universe u

section

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

variable {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {ξ : Subalgebra g.vE.integer A.K} {c : ℕ} {D : NormalizedResidueFrame A ξ c} {L : FunctionFieldForm g A.K} {Rd : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LevelResidueField A ξ L}

theorem liesOver_restrictSubalgebra (Fm : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.ResidueFieldForm D L Rd) {R₀ : Subalgebra g.vE.integer D.K'} {P : Subalgebra g.vE.integer A.K} (hb : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.LiesOver A.variety D.ρ R₀ P)
    (hPl : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra P) : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.LiesOver (L.formSpace A.variety) Rd.ρs (Fm.toFunctionFieldForm.restrictSubalgebra R₀) (L.restrictSubalgebra P) := by
  obtain ⟨hPX, hPξ, hdle, hdN⟩ := hb
  have hPξ' : L.restrictSubalgebra P ≤ L.restrictSubalgebra ξ := fun _ hx => hPξ hx
  refine ⟨⟨P, hPX, rfl⟩, hPξ', ?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    show Fm.ι (Rd.ρs f) ∈ R₀
    rw [Fm.tie]
    exact hdle ⟨L.restrictSubalgebraHom ξ f, hf, rfl⟩
  · rintro _ ⟨⟨f, hf, rfl⟩, hnu⟩
    refine (mem_nonunitsIn_restrictSubalgebra_iff Fm.toFunctionFieldForm R₀ _).2 ?_
    show Fm.ι (Rd.ρs f) ∈ _
    rw [Fm.tie]
    refine hdN ⟨⟨L.restrictSubalgebraHom ξ f, hf, rfl⟩, fun hu => hnu ?_⟩
    have h1 := isUnitIn_of_isUnitIn_residueImage D.res.res hPξ hPl (f := L.restrictSubalgebraHom ξ f) hf hu
    exact isUnitIn_residueImage hPξ' ((isUnitIn_restrictSubalgebra_iff L P (f : L.FormField)).2 h1)

end

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.RestrictionLiesOver
