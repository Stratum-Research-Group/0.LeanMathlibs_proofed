import Foliation.AllRanks.Global.Assembly.ZariskiChartsTheorem
import Foliation.AllRanks.Global.Assembly.OverlapCommonEtaleChartProof
import Foliation.AllRanks.Global.Assembly.ChartLayerAssemblyWithOverlap
import Foliation.AllRanks.Global.Assembly.OverlapClauseToSchemes
import Foliation.AllRanks.Global.Assembly.HypothesisFreeWithOverlapClause

universe u

namespace Foliation.AllRanks.Global.Assembly

theorem foliationReductionAnyRankEtaleOverlaps_of_listedStructuresGlue
    (hP4 : ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
      (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K), ListedStructures.ListedStructuresGlue K F X π) :
    Statement.FoliationReductionAnyRankEtaleOverlaps.{u} :=
  foliationReductionAnyRankEtaleOverlaps_of_zariskiOrbifoldChartsExistRadicalInAlgClosedWithEtaleOverlaps
    (zariskiOrbifoldChartsExistRadicalInAlgClosedWithEtaleOverlaps_of_existsCompatibleTopKummerChartsOfRadical Foliation.AllRanks.Global.Assembly.overlapCommonEtaleChart kummerAutomorphismFixingPointIsTrivial integralClosureFractionField integralClosureGaloisStable integralClosureSmoothOffDivisor_holds dominatesVanishingLocusIffEquationMemPrime_holds PrincipalizationRule.existsGoodPrincipalizationRule
      (existsCompatibleTopKummerChartsOfRadical_of_steps (foliationSettingOfRadicalIdeal_of_isFreeSGTangentAtIffIsFreeStronglyGoodAt isFreeSGTangentAtIffIsFreeStronglyGoodAt) (existsNormalizedBlowupFrame_of_unitLocusIsAdapted_genericPointIsStronglyVeryGood unitLocusIsAdapted_holds genericPointIsStronglyVeryGood)
        (existsListedPieceInEverySetting_of_adaptedLemmas_gRho (fun _ _ _ _ _ K F X π => EtaleSpreading.adaptedNbhdExists K F X π)
          (fun _ _ _ _ _ K F X π => EtaleSpreading.adaptedPoints_inheritData K F X π) (fun _ _ _ _ _ K F X π => EtaleSpreading.adaptedPreGood K F X π)
          hP4) normalizedBlowupModelIsCompleteNormal exists_topChart_cover trivAffine_kummerChart_compatible)
      (Foliation.AllRanks.Global.Assembly.principalizedResolutionProperties_of_clauses Foliation.AllRanks.Global.Assembly.resolvedLocalRingsContainBase Foliation.AllRanks.Global.Assembly.resolvedLocalRingsInFractionField Foliation.AllRanks.Global.Assembly.resolvedLocalRingsSeparated Foliation.AllRanks.Global.Assembly.resolvedLocalRingsComplete Foliation.AllRanks.Global.Assembly.resolvedLocalRingsRegular Foliation.AllRanks.Global.Assembly.resolvedLocalRingsIsoOffDivisor
        Foliation.AllRanks.Global.Assembly.resolvedLocalRingsDerivationStable Foliation.AllRanks.Global.Assembly.resolvedLocalRingsAutStable (Foliation.AllRanks.Global.Assembly.resolvedLocalRingsSmoothStableCover_of_generatorsSnc Foliation.AllRanks.Global.Assembly.generatorsSncOnChart))
      (freeStronglyGoodTangentModule_of_span_on_off tangentModuleSpannedByForms_holds tangentModuleStronglyGoodOnBoundary_holds tangentModuleStronglyGoodOffBoundary_holds) interSubfield_fg_localRings_of_galoisStable valuationRing_dominates_interSubfield_member
      (kummerQuotientModelSeparated_of_resolvedLocalRingsSmoothStableCover (Foliation.AllRanks.Global.Assembly.resolvedLocalRingsSmoothStableCover_of_generatorsSnc Foliation.AllRanks.Global.Assembly.generatorsSncOnChart)) interSubfield_dominates_localRing_of_member interSubfield_member_eq_localRing_offCentre
      kummerPieceIsFaithfulAbelianQuotient stronglyGoodOffBoundaryOnKummerChart_holds)

end Foliation.AllRanks.Global.Assembly

namespace Foliation.AllRanks.Global.Assembly

theorem foliationReductionAnyRankEtaleOverlaps_holds : Statement.FoliationReductionAnyRankEtaleOverlaps.{u} :=
  foliationReductionAnyRankEtaleOverlaps_of_listedStructuresGlue ListedStructures.listedStructuresGlue_forall

theorem foliationReductionAnyRankSingularLocusEtaleOverlaps_holds : Statement.FoliationReductionAnyRankSingularLocusEtaleOverlaps.{u} :=
  foliationReductionAnyRankSingularLocusEtaleOverlaps_of_leaves foliationReductionAnyRankEtaleOverlaps_holds regularPointIsSmooth_holds singularLocusIsClosed_holds
    regularPointIsFreeStronglyGood_holds

theorem foliationReductionAnyRankBadLocusEtaleOverlaps_of_badLocus_isClosed (hBC : BadLocusIsClosed.{u}) : Statement.FoliationReductionAnyRankBadLocusEtaleOverlaps.{u} :=
  foliationReductionAnyRankBadLocusEtaleOverlaps_of_leaves foliationReductionAnyRankEtaleOverlaps_holds regularPointIsSmooth_holds hBC functionFieldDerivationsFinite

theorem foliationReductionAnyRankBadLocusEtaleOverlaps_holds : Statement.FoliationReductionAnyRankBadLocusEtaleOverlaps.{u} :=
  foliationReductionAnyRankBadLocusEtaleOverlaps_of_badLocus_isClosed badLocus_isClosed

end Foliation.AllRanks.Global.Assembly
