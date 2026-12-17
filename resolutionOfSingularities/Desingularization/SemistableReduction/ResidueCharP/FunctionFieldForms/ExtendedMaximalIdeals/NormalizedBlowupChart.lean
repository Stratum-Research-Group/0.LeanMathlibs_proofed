import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.NormalizedBlowupCover
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FormModelOfChartCover
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.NormalizedBlowupForm

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.NormalizedBlowupCharts

section
variable {kk : Type u} [Field kk] [IsAlgClosed kk] {g : RankOneBase kk} [CharZero g.Eb] {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K}
variable {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {s : FormModel L X} {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} {𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField}

theorem normalizedBlowup_isAffineChart (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) (h𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf s.𝒳 𝔍) (hD : IsIdealForm s J 𝔍) (hr : PiSpanIsRadical s 𝔍)
    (A : Subalgebra g.vE.integer K) (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) (hAX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J) (hAL : IsChartDefinedOverForm L A) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (L.restrictSubalgebra A) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (L.restrictSubalgebra A) ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup s.𝒳 𝔍 := by
  obtain ⟨s0⟩ := nonempty_formModel_of_isCoveredByFormCharts L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) (isSeparatedVariety_spec hA) (isCoveredByFormCharts_spec hA hAL)
  refine ⟨(s0.chart A hA subset_rfl hAL).1, ?_⟩
  intro S hS
  obtain ⟨q, hq, rfl⟩ := hS
  obtain ⟨P, hP, hPq⟩ := exists_comap_restrictSubalgebraHom_eq hAL hq
  have h := restrictSubalgebra_mem_normalizedBlowup hX h𝔍 hD hr (hAX ⟨P, hP, rfl⟩)
  rwa [restrictSubalgebra_localizationAt hAL hP, hPq] at h

noncomputable def normalizedBlowupFormModel (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) (h𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf s.𝒳 𝔍) (hD : IsIdealForm s J 𝔍) (hr : PiSpanIsRadical s 𝔍) :
    FormModel L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J) where
  𝒳 := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup s.𝒳 𝔍
  var := ((normalizedBlowupProperties_valuation L).var s.var h𝔍).1
  sub := fun _ hR' => restrictSubalgebra_mem_normalizedBlowup hX h𝔍 hD hr hR'
  cov := isCoveredByFormCharts_normalizedBlowup hX h𝔍 hD hr
  loc := fun _ hS' => exists_eq_restrictSubalgebra_of_mem_normalizedBlowup hX h𝔍 hD hr hS'
  chart := fun A hA hAX hAL => normalizedBlowup_isAffineChart hX h𝔍 hD hr A hA hAX hAL

end

theorem _root_.Desingularization.SemistableReduction.LevelIdeals.normalizedBlowup_isChartDefinedOverForm : normalizedBlowupForm.{u} := by
  intro kk _ _ g _ K _ _ L X s J 𝔍 hX _ h𝔍 hD hr
  exact ⟨Desingularization.SemistableReduction.LevelIdeals.NormalizedBlowupCharts.normalizedBlowupFormModel hX h𝔍 hD hr, rfl⟩

end Desingularization.SemistableReduction.LevelIdeals.NormalizedBlowupCharts
