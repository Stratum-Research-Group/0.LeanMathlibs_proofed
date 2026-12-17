import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.NormalizedBlowupCover
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FormModelOfChartCover
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.NormalizedBlowupForms
import Desingularization.SemistableReduction.FormDescent.FunctionFieldForms.LevelBlowupCharts.NormalizedBlowupFormCover
import Desingularization.SemistableReduction.FormDescent.FunctionFieldForms.FormModelBlowup
import Mathlib
import Desingularization.SemistableReduction.FormDescent.FunctionFieldForms.LevelBlowupCharts.BaseChangeBlowupChart
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedBlowupCharts
open Desingularization.SemistableReduction.LevelIdeals.NormalizedBlowupCharts
section
variable {kk : Type u} [Field kk] [IsAlgClosed kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K}
variable {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {s : FormModel L X} {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} {𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField}

theorem restrictSubalgebra_isAffineChart_and_spec_subset (hRF : Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE) (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) (h𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf s.𝒳 𝔍) (hD : IsIdealForm s J 𝔍) (hr : PiSpanIsRadical s 𝔍)
    (A : Subalgebra g.vE.integer K) (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) (hAX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J) (hAL : IsChartDefinedOverForm L A) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (L.restrictSubalgebra A) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (L.restrictSubalgebra A) ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup s.𝒳 𝔍 := by
  obtain ⟨s0⟩ := nonempty_formModel_of_isCoveredByFormCharts L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) (isSeparatedVariety_spec hA) (isCoveredByFormCharts_spec hA hAL)
  refine ⟨(s0.chart A hA subset_rfl hAL).1, fun S hS => ?_⟩
  obtain ⟨q, hq, rfl⟩ := hS
  obtain ⟨P, hP, hPq⟩ := exists_comap_restrictSubalgebraHom_eq hAL hq
  have h := Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedBlowupCharts.restrictSubalgebra_mem_normalizedBlowup hRF hX h𝔍 hD hr (hAX ⟨P, hP, rfl⟩)
  rwa [Desingularization.SemistableReduction.LevelIdeals.NormalizedBlowupCharts.restrictSubalgebra_localizationAt hAL hP, hPq] at h

noncomputable def formModelNormalizedBlowup (hRF : Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE) (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) (h𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf s.𝒳 𝔍) (hD : IsIdealForm s J 𝔍) (hr : PiSpanIsRadical s 𝔍) :
    FormModel L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J) where
  𝒳 := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup s.𝒳 𝔍
  var := ((Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedBlowupCharts.normalizedBlowupCharts_of_normalizationIsFG hRF L).var s.var h𝔍).1
  sub := fun _ hR' => Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedBlowupCharts.restrictSubalgebra_mem_normalizedBlowup hRF hX h𝔍 hD hr hR'
  cov := Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedBlowupCharts.isCoveredByFormCharts_normalizedBlowup hRF hX h𝔍 hD hr
  loc := fun _ hS' => Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedBlowupCharts.exists_restrictSubalgebra_eq_of_mem_normalizedBlowup hRF hX h𝔍 hD hr hS'
  chart := fun A hA hAX hAL => Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedBlowupCharts.restrictSubalgebra_isAffineChart_and_spec_subset hRF hX h𝔍 hD hr A hA hAX hAL

end
end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedBlowupCharts

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

theorem existsFormModelBlowupOfReducedSpecialFiber : ExistsFormModelBlowupOfReducedSpecialFiber.{u} := by
  intro kk _ _ g hRF K _ _ L X s J 𝔍 hX _ h𝔍 hD hr
  exact ⟨Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedBlowupCharts.formModelNormalizedBlowup hRF hX h𝔍 hD hr, rfl⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
