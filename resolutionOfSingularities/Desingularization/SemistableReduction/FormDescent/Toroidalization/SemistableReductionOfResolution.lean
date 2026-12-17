import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.DiscreteLevelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.EtaleHorizontalCut
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.HorizontalPoints
import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.SemistableReductionImplications
import Desingularization.SemistableReduction.ResidueCharP.SemistableReductionOfResidueChar
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.Dehomogenization.FinitePresentationTorsionFree
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.StandardSemistableRings.ValuationRingEssFiniteType
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.Defectless.GaussRingIntegralClosure
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.GaussRings.PolynomialRingIntegralClosure
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.NoetherNormalization.IntegralClosureFiniteType
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.ValuationConditionOfIntegralClosure
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.PerfectFieldFoundations
universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

theorem resolutionImpliesSemistableReduction_of_blowupDescends (hG : ExistsRankOneBaseFor.{u}) (hA : Desingularization.SemistableReduction.LevelSubrings.FieldExtensionPropertyPosChar.{u}) (hR : ValuationConditionOfResolution.{u}) (hS : SemistableRefinementOfMonomialization.{u})
    (hK : RelativeExtensionOfResolution.{u}) (hM : ExistsGoodNormalizedBlowupOfRelativeExtension.{u}) (hW : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.ExistsSemistableBlowupFormOfGoodBlowup.{u}) (hD : SemistableBlowupDescendsToFracField.{u}) (hB : SemistableReductionOfBlowupOverFracField.{u}) :
    ResolutionResidueCharPImpliesSemistableReduction.{u} := by
  intro hTR hDilatedUnimodularRefinement p _ O _ _ _ hp
  obtain ⟨kk, _, _, _, g, ι, hg⟩ := hG p O hp
  have rft : Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE := hR hTR p kk g
  have ssr : ExistsSemistableMonomialRefinement g := hS hDilatedUnimodularRefinement p kk g rft
  have t51 : RelativeExtensionForAllFrames g := hK hTR p kk g (hA p kk) rft ssr
  have good := hM p kk g rft t51
  have kss := hW p kk g rft good ssr
  have desc := hD p kk g rft kss
  exact hB p kk O g ι hg rft desc

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
