import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.FormsAtLargeLevels
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelModel
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationAxioms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartDefs
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LevelPresentations
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelModelConditions
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.HorizontalPoints
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem exists_discreteLevel_of_formModel [IsAlgClosed kk] (g : RankOneBase kk) (hdir : FieldFormsDirected.{u}) (hBr : FieldFormRangeIffIsLevel.{u}) (h0 : HasFormMonotone.{u}) (h1 : AdjoinHasForm.{u})
    (h7 : PresentationOverFormMonotone.{u}) (hEventuallyExistsGradedSpread : EventuallyExistsGradedSpread.{u}) (hGr : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.GradedSubalgebraProperties L.valuation) : FormsExistAtLargeLevels g := by
  intro A
  obtain ⟨L₀, htor, hM⟩ := exists_isPresentationOverForm_chain hBr A
  have hd := (hdir kk g A.K).1
  have e1 := hEventuallyExistsGradedSpread kk g A.K A.j A.F (BoundaryIdealOnBase.boundaryIdeal_eq_groundConstantIdealOnBase A.F) ⟨L₀⟩
  have e2 : EventuallyLarge fun L : FunctionFieldForm g A.K => ∀ m ∈ A.c.M, ∀ i, IsChartDefinedOverForm L (m.A i) :=
    eventuallyLarge_forall_families hdir A L₀ (P := fun m i L => IsChartDefinedOverForm L (m.A i))
      fun m _ i => ChartDefinedOverForm.eventuallyLarge_isChartDefinedOverForm_of_fg hdir h0 h1 L₀ (m.A i) (m.chart i).1.1
  have e3 : EventuallyLarge fun L : FunctionFieldForm g A.K => L₀ ≤ L := ⟨L₀, fun _ h => h⟩
  obtain ⟨L₁, hL₁⟩ := EventuallyLarge.and hd e1 (EventuallyLarge.and hd e2 e3)
  refine ⟨L₁, fun L hL => ?_⟩
  obtain ⟨⟨s, G', hinvSp, -, -, hG'pc, hlg⟩, hch, h0L⟩ := hL₁ L hL
  have hs := BoundaryIdealOnBase.model_eq_formSpace s
  have hvar : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (L.formSpace A.variety) := hs ▸ s.var
  refine ⟨s.cov, hvar, ?_, ?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨A', hA', hinv, hSA, hsub⟩ := hinvSp S (by rw [hs]; exact hS)
    refine ⟨A', hA', fun f hf => ?_, hSA, by rw [hs] at hsub; exact hsub⟩
    obtain ⟨t, c, hc, hsum⟩ := (hGr L.toDiscreteSubfieldOver).decomp hinv hf
    exact ⟨t, c, fun l _ => ⟨(hc l).2, (hG'pc l _).1 (hc l).1⟩, hsum⟩
  · intro S hS hU
    rw [← hs] at hS ⊢
    exact hlg S hS hU
  · exact BoundaryIdealOnBase.presentationPreserves_of_isPresentationOverForm ((h7 kk g A.K L₀ _ htor).1 L h0L)
  · intro m hm i
    have hp := (h7 kk g A.K L₀ _ (hM m hm i)).1 L h0L
    exact ⟨hch m hm i, BoundaryIdealOnBase.presentationPreserves_of_isPresentationOverForm hp, hp.2⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
