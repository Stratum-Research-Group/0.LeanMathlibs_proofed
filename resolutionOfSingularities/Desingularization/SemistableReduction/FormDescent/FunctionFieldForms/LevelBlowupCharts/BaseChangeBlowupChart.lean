import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.NormalizedBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.SmallElements
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.NormalizedBlowupDomination
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ChartSpanIntegers
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IntegrallyClosedReducedFiber
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FieldFormsDirectedCriterion
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ExtendedMaximalIdeal
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LocallyGeneratedIdeal
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LocalizationNonunits
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.FiniteNormalizationOfForm
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.GroundResidueMap
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationAtForms.LevelPropertiesDiscrete
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedBlowupCharts
open Desingularization.SemistableReduction.LevelIdeals.NormalizedBlowupCharts

theorem normalizedBlowupCharts_of_normalizationIsFG {kk : Type u} [Field kk] [IsAlgClosed kk] {g : RankOneBase kk} (hRF : Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE) {K : Type u} [Field K] [Algebra g.Eb K]
    (L : FunctionFieldForm g K) : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts L.valuation L.FormField :=
  (levelProperties_hold_of_discrete kk g hRF).normalizedBlowupCharts L

section
variable {kk : Type u} [Field kk] [IsAlgClosed kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K}
variable {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {s : FormModel L X} {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} {𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField}

namespace BaseChangeBlowupChart
variable (d : BlowupChartData s J 𝔍) {t : L.FormField}

theorem isAffineChart_levelBlowupChart (hRF : Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE) (t : L.FormField) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (d.levelBlowupChart t) :=
  ((Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedBlowupCharts.normalizedBlowupCharts_of_normalizationIsFG hRF L).blc_chart d.hA' d.fin).1

theorem baseChangeBlowupChart_fg (hRF : Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE) (t : L.FormField) : (d.baseChangeBlowupChart t).FG := by
  obtain ⟨σ, hσ⟩ := (Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedBlowupCharts.BaseChangeBlowupChart.isAffineChart_levelBlowupChart d hRF t).1
  classical
  refine ⟨σ.image L.incl, ?_⟩
  show Algebra.adjoin g.vE.integer ((σ.image L.incl : Finset K) : Set K) = L.baseChangeSubalgebra (d.levelBlowupChart t)
  rw [← hσ, baseChangeSubalgebra_adjoin_eq_adjoin_image_inclusion, Finset.coe_image]

theorem isNormal_baseChangeBlowupChart (hRF : Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE) (hD : IsIdealForm s J 𝔍) (hr : PiSpanIsRadical s 𝔍) (ht : t ∈ d.T) (ht0 : t ≠ 0) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsNormal (d.baseChangeBlowupChart t) :=
  integrallyClosedOfReducedFiber_of_fieldFormsDirected fieldFormsDirected kk g K L (d.baseChangeBlowupChart t) (Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedBlowupCharts.BaseChangeBlowupChart.baseChangeBlowupChart_fg d hRF t)
    (fun b m hb hm h => d.isSmall_of_isSmall_pow hr ht ht0 b m hb hm h) (d.exists_uniformizer_pow_mul_mem_of_isIntegral hD ht ht0)

theorem baseChangeBlowupChart_eq_blowupChart (hRF : Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE) (hD : IsIdealForm s J 𝔍) (hr : PiSpanIsRadical s 𝔍) (ht : t ∈ d.T) (ht0 : t ≠ 0) :
    d.baseChangeBlowupChart t = d.blowupChart t :=
  le_antisymm (d.baseChangeBlowupChart_le_blowupChart t) (d.blowupChart_le_baseChangeBlowupChart_of_isNormal t (Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedBlowupCharts.BaseChangeBlowupChart.isNormal_baseChangeBlowupChart d hRF hD hr ht ht0))

theorem isAffineChart_baseChangeBlowupChart (hRF : Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE) (hD : IsIdealForm s J 𝔍) (hr : PiSpanIsRadical s 𝔍) (ht : t ∈ d.T) (ht0 : t ≠ 0) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (d.baseChangeBlowupChart t) :=
  ⟨Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedBlowupCharts.BaseChangeBlowupChart.baseChangeBlowupChart_fg d hRF t, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.isFractionSubalgebra_mono (d.chart_le_baseChangeBlowupChart t) d.hA.2.1,
    Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedBlowupCharts.BaseChangeBlowupChart.isNormal_baseChangeBlowupChart d hRF hD hr ht ht0⟩

end BaseChangeBlowupChart
end
end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedBlowupCharts
