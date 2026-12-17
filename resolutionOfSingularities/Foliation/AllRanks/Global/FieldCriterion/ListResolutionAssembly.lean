import Foliation.AllRanks.Global.FieldCriterion.KummerSystemUnconditional
import Foliation.AllRanks.Global.FieldCriterion.CoverBridgeFromBase
import Foliation.AllRanks.Global.FieldCriterion.NormalizedBlowupComposition
import Foliation.AllRanks.Global.FieldCriterion.CentreIsDivisorFromDVR
import Foliation.AllRanks.Global.FieldCriterion.ChartsAreEtaleCharts
import Foliation.AllRanks.Global.FieldCriterion.ComplementOfBUnchanged
import Foliation.AllRanks.Global.FieldCriterion.TowerClaimAssembly
import Foliation.AllRanks.Global.FieldCriterion.ValuationRingsContainingNormalisations
import Foliation.AllRanks.Global.FieldCriterion.EtaleChartPrimeOverPoint
import Foliation.AllRanks.Global.FieldCriterion.ClosedPointBelowBlowup
import Foliation.AllRanks.Global.FieldCriterion.FieldCriterionFromInputs
import Foliation.AllRanks.Global.FieldCriterion.TransportOfGoodCovers
import Foliation.AllRanks.Global.FieldCriterion.NonzeroSectionOnTrivialisedAffine
import Foliation.AllRanks.Global.FieldCriterion.ListResolutionEmptyExtraList
import Foliation.AllRanks.Global.FieldCriterion.ListResolutionWithBIdeals
import Foliation.AllRanks.Global.FieldCriterion.FrameBetaIsIdeal
import Foliation.AllRanks.Global.Stages.NormalizationEtaleBaseChange
import Foliation.AllRanks.Global.LocalGoodness.ListedPieceLemmasOfGoodStarProperties
import Foliation.AllRanks.Global.LocalGoodness.PiPrincipalNearPoints
import Foliation.AllRanks.Global.LocalGoodness.FinerCovers
import Foliation.AllRanks.Global.InvariantIdeals.EtaleBaseChangeGoodCoverClosure
import Foliation.AllRanks.Global.InvariantIdeals.FinerCoverGoodProof
import Foliation.AllRanks.Global.LocalGoodness.ValuationExtensionAlongEtale
import Foliation.AllRanks.Global.LocalGoodness.ListedPieceFactsProved
import Foliation.AllRanks.Global.FieldCriterion.ValuativeCriterionFromProperAndCentre
import Foliation.AllRanks.Global.FieldCriterion.BlowupKummerCoverReduction
import Foliation.AllRanks.Global.FieldCriterion.RootStepFromHenselisation
import Foliation.AllRanks.Global.FieldCriterion.FieldCriterionFromKummerInvariance
import Foliation.AllRanks.Global.FieldCriterion.LocalFieldFromDecompositionRing
import Foliation.AllRanks.Global.FieldCriterion.KummerInvarianceOfDivisorialSpan
import Foliation.AllRanks.Global.FieldCriterion.KummerSystemFibreProductCover
import Foliation.AllRanks.Global.FieldCriterion.RootOfUnitInRefinedEtaleNbhdProof
import Foliation.AllRanks.Global.FieldCriterion.CommonEtaleNeighbourhood
import Foliation.AllRanks.Global.FieldCriterion.ReesValuationRingInLocalizationAtCentre
import Foliation.AllRanks.Global.FieldCriterion.DecompositionRingEtale
import Foliation.AllRanks.Global.FieldCriterion.ResolutionCoverLocalized
import Foliation.AllRanks.Global.FieldCriterion.ValuativeProperFromTwist
import Foliation.AllRanks.Global.FieldCriterion.LocalizedAdmissibleCoverHolds
import Foliation.AllRanks.Global.Stages.TwistOfPrimes

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness FieldCriterion

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

def KummerSystemsSeparate : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (af : IdealSheaf k K)
    (Mb : DivisorList k K), ListedBlowupData K F X π ff V La af Mb →
    ∀ CS : Stages.ChartSystem k E K, IsKummerChartSystem K F X π ff V La af Mb CS → CoveredPairSeparated K (normalizedBlowup V af) CS

theorem kummerChartGoodOfHenselianCover_of_goodKummerChartDescends (hD : GoodKummerChartDescends K F X π) :
    KummerChartGoodOfHenselianCover K F X π :=
  kummerChartGoodOfHenselianCover_holds

theorem chartFieldKummerForm_of_decompositionRingEtaleLocally (hDec : DecompositionRingEtaleLocally k E) : ChartFieldKummerForm K F X π :=
  chartFieldKummerForm_of_localFieldComparisonAtClosedPoint_of_rootOfUnit K F X π (localFieldComparisonAtClosedPoint_of_decompositionRingEtaleLocally hDec K X π) (unitRootInRefinedEtaleNbhd K X π)

theorem nonEtaleLocusOver_of_isKummerChartSystem : FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (af : IdealSheaf k K)
    (Mb : DivisorList k K), ListedBlowupData K F X π ff V La af Mb → ∀ CS : Stages.ChartSystem k E K,
    IsKummerChartSystem K F X π ff V La af Mb CS → Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS →
    NonEtaleLocusOver K F X π ff V af Mb CS :=
  fun h0 ff _V _La _af _Mb hD _CS hK _ => nEOver_of_isKummerChartSystem K F X π h0 ff hD hK

theorem resolutionForLists_holds' :
    ResolutionForLists K F X π := by
  intro h0 ff V La af Mb hD
  refine ⟨blowupKummerCover_of_forall_separated K F X π h0 ff hD
    (fun CS hK => coveredPairSeparated_of_isKummerChartSystem K F X π h0 ff hD hK), ?_⟩
  intro CS hK hCP S hS
  obtain ⟨h2, h3⟩ := lastStepBlowupAndListed_of_localizedAdmissibleCover K F X π h0 EtaleSpreading.isKummerDatum_of_trivAffine
    kummerChartGoodOfHenselianCover_holds listedPiece_of_goodStar_cover
    (chartFieldKummerForm_of_decompositionRingEtaleLocally K F X π decompositionRingEtaleLocally) InvariantIdeals.etaleBaseChangeGoodCoverStable
    (localizedAdmissibleCover K F X π) ff hD hK hCP hS
  have h5 : ResolutionForListsInvariance K F X π :=
    resolutionForListsInvariance_of_valuativeProperOnEtaleCharts_of_localizationAtCentreIsDVR K F X π (valuativeProperOnEtaleCharts_of_tensorPrimeLiesOnTwistComponent K F X π Stages.tensorPrimeLiesOnTwistComponent)
      (localizationAtCentreIsDVR K F X π)
  exact ⟨h2, h3, isEtaleChart_and_derivation_preserves_of_isResolutionOutput K F X π hCP hS, h5 h0 ff V La af Mb hD CS hK hCP S hS⟩

theorem resolutionForLists_holds : ResolutionForLists K F X π := resolutionForLists_holds' K F X π

theorem resolutionAlongIdealIsPiece_of_resolutionForLists (h3 : ResolutionForLists K F X π) : ResolutionAlongIdealIsPiece K F X π :=
  resolutionAlongIdealIsPiece_of_frameReducedIdealIsIdeal K F X π frameReducedIdealIsIdeal_holds h3

theorem listedStructureSeesIdeals_of_resolutionForLists (h3 : ResolutionForLists K F X π) :
    ListedStructureSeesIdeals K F X π :=
  listedStructureSeesIdeals_of_resolutionAlongIdealIsPiece K F X π frameReducedIdealIsIdeal_holds (resolutionAlongIdealIsPiece_of_resolutionForLists K F X π h3)
    listedPiece_effective_list

end Foliation.AllRanks.Global.FieldCriterion

end
