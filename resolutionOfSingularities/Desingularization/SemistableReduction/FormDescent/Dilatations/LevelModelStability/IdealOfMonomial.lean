import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.MonomialMultipleIdeal
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.VerticalDilatation
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelModelConditions
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.HIdealDivision
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.MonomialsAtPoint
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.MonomialClosureAtLogSmoothPoint
import Mathlib
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.VerticalToricStructure.VerticalLocalToricProperties
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.DilatationGenerators
import Desingularization.SemistableReduction.FormDescent.Dilatations.GoodLocusModelStars
import Desingularization.SemistableReduction.FormDescent.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullAndRankOneHypotheses
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullPropertiesAtPoints
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.ComplementOfOpenZeroLocus
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.CoherenceAtChartsAndPoints
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.CoefficientSpanFiniteness
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.EtaleFlatnessRelation
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.VerticalDimensionFormula
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.SpecialFiberDimensionFormula
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ValuedFieldFoundations
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ChartMinimalPrimes
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FiniteLevelMoves
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.DiscreteBaseNoetherian
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.FiniteNormalizationOfForm
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.RankOneValuationDomination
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
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.LevelPropertiesAtEveryLevel
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.IdealOfMonomial
open Desingularization.SemistableReduction.LevelIdeals.MonomialMultipleIdeal

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk}
variable {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : FunctionFieldForm g A.K} {𝔰 : IdealSheaf L.valuation L.FormField} {G Y : ModelSpace L.valuation L.FormField} {ξ : Subalgebra L.valuation.integer L.FormField} {φ : IdealSheaf L.valuation L.FormField}

theorem idealOfMonomial_subset_closure_of_not_isUnitIn (hV : VerticalSetting A L 𝔰 G Y ξ φ) {x : L.FormField} (hx : x ∈ monomialsAtPoint L ξ) :
    ¬ IsUnitIn ξ x → ∀ S ∈ Y, monomialMultipleIdeal L ξ x S ⊆ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ S := by
  intro hnu S hS f hf
  refine ⟨hf.1, fun hSξ => ⟨hSξ hf.1, fun hu => hnu ?_⟩⟩
  have hd := _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation.hIdealDivMemBelow g A L 𝔰 G Y ξ φ hV x hx S hS hSξ f hf
  refine ⟨hx.1, hx.2.1, ?_⟩
  have : x⁻¹ = f / x * f⁻¹ := by
    have := hu.2.1; have := hx.2.1
    field_simp
  rw [this]; exact ξ.mul_mem hd hu.2.2

theorem isMonomial_idealOfMonomial_of_isLogSmooth (hNb : NormalizedBlowupAtEveryLevel g) (hLM : LogChartMonomialsUnitTimesTerm.{u}) (hV : VerticalSetting A L 𝔰 G Y ξ φ) {x : L.FormField} (hx : x ∈ monomialsAtPoint L ξ) :
    ∀ S ∈ Y, IsLogChartPoint L Y S → IsMonomialAt L (monomialMultipleIdeal L ξ x) S := by
  classical
  intro S hS hlg
  have hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation := specLocalization_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver)
  have hVr : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation := varietyProperties_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver)
  have hKr : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.KrullDomainProperty L.valuation := krullDomainProperty_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver)
  have hW : IsSeparatedVariety (levelModel A L 𝔰) := ((hNb L).var hV.ok.var hV.mod.idl).1
  obtain ⟨A', ⟨r, s, m, t, e, z, hA'⟩, hSA', hA'Y⟩ := hlg
  have hA'S : A' ≤ S := (hB.spec_iff.1 hSA').2.1
  let Sg : Finset (Subalgebra L.valuation.integer L.FormField) := (finite_setOf_isVerticalHeightOneLocalization hB hKr hV).toFinset.filter (fun ν => S ≤ ν)
  have hmem : ∀ ν, ν ∈ Sg ↔ IsVerticalHeightOneLocalization L ξ ν ∧ S ≤ ν := fun ν => by simp [Sg]
  have hSg : ∀ R ∈ Sg, R ∈ spec A' ∧ S ≤ R ∧ span R ((fun R => span R {x}) R) = (fun R => span R {x}) R ∧
      (fun R => span R {x}) R = span R ((fun R => span R {x}) R ∩ monomialsAtPoint L R) := by
    intro R hR
    obtain ⟨hν, hSR⟩ := (hmem R).1 hR
    refine ⟨hVr.chart_mem hW (hA'Y.trans hV.op.1) (hV.op.1 (mem_modelSpace_of_isVerticalHeightOneLocalization hB hV hν)) (hA'S.trans hSR), hSR, ?_,
      MonomialIdealExponents.isMonomialAt_of_eq_span (J := fun R => span R {x}) rfl (Set.singleton_subset_iff.2 (MonomialIdealExponents.monomialsAtPoint_mono hν.1 hx))⟩
    show ((Submodule.span R ((Submodule.span R {x} : Submodule R L.FormField) : Set L.FormField) : Submodule R L.FormField) : Set L.FormField) = _
    rw [Submodule.span_eq]; rfl
  obtain ⟨𝔠, h𝔠, heq⟩ := MonomialIdealExponents.exists_isMonoidIdeal_inter_finset_eq_monomialIdeal hLM hA' hSA' Sg (fun R => span R {x}) hSg
  have hI : monomialMultipleIdeal L ξ x S = monomialIdeal L e 𝔠 S := by
    rw [← heq]
    ext f
    exact ⟨fun hf => ⟨hf.1, fun R hR => hf.2 R ((hmem R).1 hR).1 ((hmem R).1 hR).2⟩,
      fun hf => ⟨hf.1, fun ν hν hSν => hf.2 ν ((hmem ν).2 ⟨hν, hSν⟩)⟩⟩
  exact MonomialIdealExponents.isMonomialAt_of_eq_monomialIdeal hA' hB hSA' h𝔠.1 hI
end
variable {kk : Type u} [Field kk]

theorem idealOfMonomialWellBehaved_of_coherent (g : RankOneBase kk) (hC : MonomialMultipleIdealCoherent g) (hNb : NormalizedBlowupAtEveryLevel g) (hLM : LogChartMonomialsUnitTimesTerm.{u}) (hK : LevelModelStrictStability g) : MonomialIdealsCoherentStable g := by
  intro A L 𝔰 G Y ξ φ hV x hx
  have hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation := specLocalization_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver)
  exact ⟨hC A L 𝔰 G Y ξ φ hV x hx, containsUniformizerPow_monomialMultipleIdeal hV hx, isStrictlyStable_monomialMultipleIdeal hK hB hV hx,
    Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.IdealOfMonomial.isMonomial_idealOfMonomial_of_isLogSmooth hNb hLM hV hx, Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.IdealOfMonomial.idealOfMonomial_subset_closure_of_not_isUnitIn hV hx⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.IdealOfMonomial
