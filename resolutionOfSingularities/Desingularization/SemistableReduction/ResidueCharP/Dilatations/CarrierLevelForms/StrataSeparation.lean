import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LogChartPointPullback
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.NormalizedBlowupLogSmoothness
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.ClosureIdealCoherence
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FormModelOfChartCover
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FormModelPoints
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem isLogChartPoint_blowup_of_dominates_over_base {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (hBlowupLogSmooth : NormalizedBlowupLogSmooth g) (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation)
    {X1 : ModelSpace L.valuation L.FormField} (hX1 : IsSeparatedVariety X1) {J : IdealSheaf L.valuation L.FormField} (hJ : IsCoherentIdealSheaf X1 J) (hJπ : ContainsUniformizerPow L X1 J) (hmono : ∀ S ∈ X1, IsLogChartPoint L X1 S → IsMonomialAt L J S)
    {R1 : Subalgebra L.valuation.integer L.FormField} (hR1 : R1 ∈ X1) (hlg : IsLogChartPoint L X1 R1) {R : Subalgebra L.valuation.integer L.FormField} (hR : R ∈ normalizedBlowup X1 J)
    (hdom : Dominates R R1) : IsLogChartPoint L (normalizedBlowup X1 J) R :=
  hBlowupLogSmooth K L X1 J hX1 hJ hJπ R1 hR1 hlg
    (fun S₁ hS₁ hle => hmono S₁ hS₁ (isLogChartPoint_of_le L hB hV hX1 hlg hS₁ hle)) R hR hdom

end Desingularization.SemistableReduction.LevelIdeals
