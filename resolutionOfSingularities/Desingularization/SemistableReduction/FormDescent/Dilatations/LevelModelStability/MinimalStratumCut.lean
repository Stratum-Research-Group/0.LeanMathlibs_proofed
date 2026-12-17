import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.StratumAbove
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PrimeStratum
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.GoodLocusModelOfEveryLevel
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.GoodPointLifts
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.MinimalStratumCut
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LocallyGoodNormalizedBlowup
import Desingularization.SemistableReduction.FormDescent.Dilatations.StarsOfLevelModelStrata
import Desingularization.SemistableReduction.FormDescent.Dilatations.ToricRefinementStrictness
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
noncomputable section
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
variable {kk : Type u} [Field kk]

section
variable {g : RankOneBase kk}

theorem goodLocus_subset_levelModel {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : FunctionFieldForm g A.K} (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts L.valuation L.FormField) {φs : IdealSheaf L.valuation L.FormField} (hL : IsAdmissibleLevel A L)
    (hG : LevelGoodLocusData A L φs) : goodLocus A L φs ⊆ levelModel A L φs := by
  intro _ hS
  exact (hN.of_princ hL.var hG.mod.idl hS.1).2 ⟨1, eq_span_one_of_one_mem_of_isSeparatedVariety hL.var hG.mod.idl hS.1 hS.2⟩

end

theorem cutOfMinimalStratum_of_monomialClosure (g : RankOneBase kk) (hM : LogChartMonomialsUnitTimesTerm.{u}) (hMonomialClosure : MonomialClosureAtLogSmoothPoint g) (hNL : NormalizedBlowupAtEveryLevel g) : CutOfMinimalStratum g := by
  intro A L φs hL hG ξ hξ R hR hRξ hmin x hx hxu
  have hN := hNL L
  have hRV : IsInClosedFiber L R :=
    ⟨(uniformizerForm_mem_monomialsAtPoint L R).1, fun hu => hξ.2.1.2 ⟨hRξ hu.1, hu.2.1, hRξ hu.2.2⟩⟩
  obtain ⟨A', ⟨r, s, m, t, e, z, hA⟩, hRA, hsub⟩ := hG.lg R hR
  obtain ⟨P, hP, hmono, hξA, hξV, hξM⟩ := exists_prime_stratum_of_isInClosedFiber hM L hA hRA hRV
  have hGN := _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.goodLocus_subset_levelModel hN hL hG
  have hcl : IsMonomialAt L (closureIdeal ξ) R :=
    hMonomialClosure A L φs φs hL hG (normalizedBlowupIsGoodLocusModel_of_everyLevel g hNL A L φs hL hG) ξ hξ R (hGN hR)
      ⟨A', ⟨r, s, m, t, e, z, hA⟩, hRA, hsub.trans hGN⟩
  have hle : localizationAt R P ≤ ξ := by
    intro y hy
    obtain ⟨a, b, hb, h⟩ := DiscreteBaseLocalization.exists_mul_eq_of_mem_localizationAt hP hy
    have hbξ : IsUnitIn ξ b := by
      by_contra hnu
      have hbcl : (b : L.FormField) ∈ closureIdeal ξ R := ⟨b.2, fun _ => ⟨hRξ b.2, hnu⟩⟩
      have hbcl' := hbcl
      rw [hcl] at hbcl'
      obtain ⟨_, hbP⟩ := exists_mem_ideal_of_mem_span P (by intro w hw; exact ⟨hw.1.1, hmono w hw.2 fun hu =>
        (hw.1.2 hRξ).2 ⟨hRξ hu.1, hu.2.1, hRξ hu.2.2⟩⟩) hbcl'
      exact hb hbP
    have hye : y = a * (b : L.FormField)⁻¹ := by rw [← h]; field_simp [hbξ.2.1]
    rw [hye]
    exact ξ.mul_mem (hRξ a.2) hbξ.2.2
  have heq : localizationAt R P = ξ := hmin (localizationAt R P) ⟨hsub hξA, hξV, hξM⟩ (self_le_localizationAt R P) hle
  rw [← heq]
  exact mem_nonunitsIn_localizationAt_of_mem hP (hmono x hx hxu)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
