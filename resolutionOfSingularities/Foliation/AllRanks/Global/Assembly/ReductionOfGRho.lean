import Foliation.AllRanks.Global.Assembly.ChartAssemblyFactored
import Foliation.AllRanks.Global.Assembly.TopLevelChartsAssembly
import Foliation.AllRanks.Global.Assembly.BlowupModelProjective
import Foliation.AllRanks.Global.Assembly.TopLevelSetting
import Foliation.AllRanks.Global.Assembly.TopLevelFrame
import Foliation.AllRanks.Global.Assembly.PrincipalizedSpecAutStable
import Foliation.AllRanks.Global.Assembly.ChartAssemblyUnconditional
import Foliation.AllRanks.Global.Assembly.DominationAndCompleteness
import Foliation.AllRanks.Global.Assembly.GaloisInvariantPieces
import Foliation.AllRanks.Global.Assembly.IsoOffCentre
import Foliation.AllRanks.Global.Assembly.KummerCompatibleLists
import Foliation.AllRanks.Global.Assembly.GenericPointStronglyVG
import Foliation.AllRanks.Global.Assembly.TopChartExtraction
import Foliation.AllRanks.Global.Assembly.AdaptedNeighbourhoodEmptyData
import Foliation.AllRanks.Global.EtaleSpreading.AdaptedPointsInheritData
import Foliation.AllRanks.Global.Assembly.LocalRhoOfAdaptedLemmas
import Foliation.AllRanks.Global.Assembly.GoodAtSubringReadingsProof
import Foliation.AllRanks.Global.EtaleSpreading.AdaptedLocalData
import Foliation.AllRanks.Global.Assembly.FreeTangentModuleFromLeaves
import Foliation.AllRanks.Global.Assembly.TangentModuleSpanProof
import Foliation.AllRanks.Global.Assembly.TangentSGOffBoundary
import Foliation.AllRanks.Global.Assembly.PrincipalAffineNeighbourhood
import Foliation.AllRanks.Global.Assembly.GeneratorsSncOnChart
import Foliation.AllRanks.Global.Assembly.SeparatednessOfStableCover
import Foliation.AllRanks.Global.Assembly.TangentSGOnBoundary
import Foliation.AllRanks.Global.Assembly.StronglyGoodEtale
import Foliation.AllRanks.Global.EtaleSpreading.AdaptedNbhdExistence

universe u

namespace Foliation.AllRanks.Global.Assembly

theorem foliationReductionAnyRank_of_gRho

    (hP4 : ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
      (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K), ListedStructures.ListedStructuresGlue K F X π) :
    Statement.FoliationReductionAnyRank.{u} := by
  have hChart : ExistsCompatibleTopKummerChartsOfRadical :=
    existsCompatibleTopKummerChartsOfRadical_of_steps (foliationSettingOfRadicalIdeal_of_isFreeSGTangentAtIffIsFreeStronglyGoodAt isFreeSGTangentAtIffIsFreeStronglyGoodAt) (existsNormalizedBlowupFrame_of_unitLocusIsAdapted_genericPointIsStronglyVeryGood unitLocusIsAdapted_holds genericPointIsStronglyVeryGood)
      (existsListedPieceInEverySetting_of_adaptedLemmas_gRho (fun _ _ _ _ _ K F X π => EtaleSpreading.adaptedNbhdExists K F X π)
        (fun _ _ _ _ _ K F X π => EtaleSpreading.adaptedPoints_inheritData K F X π)
        (fun _ _ _ _ _ K F X π => EtaleSpreading.adaptedPreGood K F X π) hP4)
      normalizedBlowupModelIsCompleteNormal exists_topChart_cover trivAffine_kummerChart_compatible
  have h7 : ResolvedLocalRingsSmoothStableCover := resolvedLocalRingsSmoothStableCover_of_generatorsSnc generatorsSncOnChart
  exact foliationReductionAnyRank_of_radicalRoute hChart resolvedLocalRingsIsoOffDivisor resolvedLocalRingsDerivationStable resolvedLocalRingsAutStable h7
    (freeStronglyGoodTangentModule_of_span_on_off tangentModuleSpannedByForms_holds tangentModuleStronglyGoodOnBoundary_holds tangentModuleStronglyGoodOffBoundary_holds) interSubfield_fg_localRings_of_galoisStable valuationRing_dominates_interSubfield_member
    (kummerQuotientModelSeparated_of_resolvedLocalRingsSmoothStableCover h7) interSubfield_dominates_localRing_of_member interSubfield_member_eq_localRing_offCentre stronglyGoodOffBoundaryOnKummerChart_holds integralClosureSmoothOffDivisor_holds
    dominatesVanishingLocusIffEquationMemPrime_holds

end Foliation.AllRanks.Global.Assembly
