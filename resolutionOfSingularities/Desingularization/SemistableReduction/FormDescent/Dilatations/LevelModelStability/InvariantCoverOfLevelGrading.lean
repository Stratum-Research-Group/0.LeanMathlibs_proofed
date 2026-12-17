import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LevelModelInvariance
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.MinimalStratumCut
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.ClosureIdealStability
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
import Mathlib
import Desingularization.SemistableReduction.FormDescent.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.GoodPointLifts
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.ClosureIdealCoherence
import Desingularization.SemistableReduction.FormDescent.Dilatations.StarsOfLevelModelStrata
import Desingularization.SemistableReduction.FormDescent.Dilatations.ToricRefinementStrictness
import Desingularization.SemistableReduction.FormDescent.Dilatations.GoodLocusModelStars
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

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

variable {kk : Type u} [Field kk]

theorem invariantCoverOfLevelModel_of_levelGradingExists (g : RankOneBase kk) (hGr : LevelGradingExists g) (hTK : LevelTorusPresentationExists g) (hTL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties L.valuation)
    (hNL : NormalizedBlowupAtEveryLevel g) : InvariantCoverOfLevelModel g := by
  intro A L 𝔰 hL hs
  obtain ⟨G, hGpc, hGinv⟩ := hGr A L hL
  obtain ⟨p, hp, hkeep⟩ := hTK A L G hGpc
  have hTor := hTL L.toDiscreteSubfieldOver
  have hI : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties L.valuation := idealSheafProperties_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver)
  have hN := hNL L
  have toLv : ∀ Y, G.IsCoveredByHomogeneousCharts Y → IsCoveredByGradedCharts A L Y := fun Y h S hS => by
    obtain ⟨A', hch, hinv, hSA, hsub⟩ := h S hS
    exact ⟨A', hch, (hGinv A').2 hinv, hSA, hsub⟩
  have hXinv : G.IsCoveredByHomogeneousCharts (L.formSpace A.variety) := fun S hS => by
    obtain ⟨A', hch, hgr, hSA, hsub⟩ := hL.inv S hS
    exact ⟨A', hch, (hGinv A').1 hgr, hSA, hsub⟩
  have hsinv : G.IsHomogeneousIdeal (L.formSpace A.variety) 𝔰 :=
    (hTor.invIdl_iff hp hXinv hs.idl).2 fun R hR => hkeep _ (hs.sst R hR A.c.tor (Or.inl rfl))
  have hW : IsSeparatedVariety (levelModel A L 𝔰) := (hN.var hL.var hs.idl).1
  have hNinv : G.IsCoveredByHomogeneousCharts (levelModel A L 𝔰) := (hN.var hL.var hs.idl).2.2.2 G hXinv hsinv
  refine ⟨toLv _ hNinv, fun 𝔞 𝔟 ha hb hsa hsb => ?_⟩
  have hainv : G.IsHomogeneousIdeal (levelModel A L 𝔰) 𝔞 :=
    (hTor.invIdl_iff hp hNinv ha).2 fun R hR => hkeep _ (hsa R hR A.c.tor (Or.inl rfl))
  have hbinv : G.IsHomogeneousIdeal (levelModel A L 𝔰) 𝔟 :=
    (hTor.invIdl_iff hp hNinv hb).2 fun R hR => hkeep _ (hsb R hR A.c.tor (Or.inl rfl))
  have h := hI.le_open (isOpenSubspace_levelModel_self hW) hb ha
  exact ⟨h.1, toLv _ (h.2 G hNinv hbinv hainv)⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
