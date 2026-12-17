import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LevelGoodLocusOfGoodCharts
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.NormalizedBlowupForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FieldFormsDirected
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FormModelOfChartCover
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LevelGoodLocusExistence
import Desingularization.SemistableReduction.FormDescent.Dilatations.GoodLocusModelStars
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.DiscreteBaseNoetherian
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.FiniteNonunitMonomialIdeals
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.FrameGoodLocus
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.StrictlyStableGoodIdeals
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
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LogChartCover
import Desingularization.SemistableReduction.FormDescent.ChartFormDescent.ChartFormDescent
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
open scoped NNReal
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
universe u
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.CubeTowers

variable {kk : Type u} [Field kk]

theorem existsLevelGoodLocus_of_goodAndSemistableLociOpen [IsAlgClosed kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (oB : SpecLocalizationProperties g.vE) (oV : VarietyProperties g.vE) (oI : IdealSheafProperties g.vE) (oIc : IntegralClosureOfIdealProperties g.vE) (hLI : GoodAndSemistableLociOpen g.vE)
    (hStrictlyStableProps : StrictlyStablePropertiesCoherentRadicalClosure g.vE) (lB : ∀ L : DiscreteSubfield g, SpecLocalizationProperties L.valuation) (hDn : EventuallyExistsIdealForm.{u}) (hEx : FormsExistAtLargeLevels g) (hC : EventuallyCarriersHaveLevelForms g) (hLg : LevelFormLogChartedOfGoodCharts g) : ExistsLevelGoodLocus g := by
  intro A
  obtain ⟨φ, hSt, hSS, hg⟩ := exists_isStableIdeal_strictlyStable_one_mem_iff_good g.vE oB oIc hLI hStrictlyStableProps A
  have hdir := (fieldFormsDirected kk g A.K).1
  obtain ⟨L₁, -⟩ := hEx A
  have e1 := hDn kk g A.K A.variety φ A.F.var hSt.1.1 (isCosupportedIn_groundConstantIdealOnBase oI A hSt) ⟨L₁⟩
  obtain ⟨L, hL⟩ := EventuallyLarge.and hdir (EventuallyLarge.and hdir (hEx A) (hC A))
    (EventuallyLarge.and hdir e1 (levelFormLogChartedOfGoodLocus_of_goodCharts g oV oI hLI (fun A => by obtain ⟨L₀, -⟩ := hEx A; exact ⟨L₀⟩) hLg A))
  obtain ⟨⟨hOK, hCa⟩, hD, hlg⟩ := hL L le_rfl
  obtain ⟨s⟩ := nonempty_formModel_of_isCoveredByFormCharts L A.variety A.F.var hOK.cov
  obtain ⟨φs, hidl, -, hdn, -⟩ := hD s
  rw [model_eq_formSpace s] at hidl
  exact ⟨L, φs, hOK, levelGoodLocusData_of_isStrictlyStable oB oI lB A L hOK hCa hSt hSS hg hidl (fun R hR => (hdn R hR).2) hlg⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
