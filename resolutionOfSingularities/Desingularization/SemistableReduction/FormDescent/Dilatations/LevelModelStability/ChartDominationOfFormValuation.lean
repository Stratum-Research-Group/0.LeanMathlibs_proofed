import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.BaseChangeMaximalIdeal
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PresentationPreservation
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.FormValuationHypotheses
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.CoefficientPreservation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.UnitScalingRadical
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.StandingHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.LogBlowupsAndGaussPoints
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
universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem chartLeOfDominates_of_formValuationHypotheses (hs : ExistsFormModelOfDefinedOverForm.{u}) (hL : ∀ {K : Type u} [Field K] [Algebra g.Eb K] (M : FunctionFieldForm g K), FormValuationHypotheses M) : ChartLeOfDominates g := by
  intro A L 𝔰 hok _ R hR S hS hdom m hm i hle
  obtain ⟨s⟩ := hs kk g g.E₀ A.K A.variety L A.F.var hok.cov
  have hT : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R := by
    obtain ⟨S0, hS0, j, hj, hj0, A₁, hA₁, hsp, hd⟩ := hR
    exact ((hL L).base.spec_iff.1 hsp).1
  obtain ⟨R₀, ⟨hR₀, hd₀⟩, -⟩ := (hL L).base.centre hT hle
  obtain ⟨R', hR', hRe⟩ := s.loc R₀ ((s.chart (m.A i) (m.chart i).1 (m.chart i).2.1 (hok.pres m hm i).1).2 hR₀)
  have e : S = R₀ := (hL L).var.dom_eq hok.var hS ⟨R', hR', hRe.symm⟩ hT hdom hd₀
  rw [e]
  exact ((hL L).base.spec_iff.1 hR₀).2.1

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
