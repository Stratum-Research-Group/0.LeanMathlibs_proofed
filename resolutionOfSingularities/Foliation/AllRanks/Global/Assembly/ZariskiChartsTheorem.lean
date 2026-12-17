import Foliation.AllRanks.Global.Assembly.StrengthenedResolution
import Foliation.AllRanks.Global.Assembly.ZariskiChartLayerAssembly
import Foliation.AllRanks.Global.Assembly.ZariskiChartsToSchemes
import Foliation.AllRanks.Global.Assembly.ZariskiChartsHypothesisFree

universe u

namespace Foliation.AllRanks.Global.Assembly

theorem foliationReductionAnyRankOpenCharts_of_leafStatements
    (hP4 : ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
      (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K), ListedStructures.ListedStructuresGlue K F X π) :
    Statement.FoliationReductionAnyRankOpenCharts.{u} := by
  have hLOC : ExistsListedPieceInEverySetting.{u} :=
    existsListedPieceInEverySetting_of_adaptedLemmas_gRho (fun k E _ _ _ K F X π => EtaleSpreading.adaptedNbhdExists K F X π)
      (fun k E _ _ _ K F X π => EtaleSpreading.adaptedPoints_inheritData K F X π) (fun k E _ _ _ K F X π => EtaleSpreading.adaptedPreGood K F X π) hP4
  have hTLR : ExistsCompatibleTopKummerChartsOfRadical.{u} :=
    existsCompatibleTopKummerChartsOfRadical_of_steps (foliationSettingOfRadicalIdeal_of_isFreeSGTangentAtIffIsFreeStronglyGoodAt isFreeSGTangentAtIffIsFreeStronglyGoodAt) (existsNormalizedBlowupFrame_of_unitLocusIsAdapted_genericPointIsStronglyVeryGood unitLocusIsAdapted_holds genericPointIsStronglyVeryGood) hLOC
      normalizedBlowupModelIsCompleteNormal exists_topChart_cover trivAffine_kummerChart_compatible
  have h3a : PrincipalizedResolutionProperties.{u} :=
    principalizedResolutionProperties_of_clauses resolvedLocalRingsContainBase resolvedLocalRingsInFractionField resolvedLocalRingsSeparated resolvedLocalRingsComplete resolvedLocalRingsRegular
      resolvedLocalRingsIsoOffDivisor resolvedLocalRingsDerivationStable resolvedLocalRingsAutStable (resolvedLocalRingsSmoothStableCover_of_generatorsSnc generatorsSncOnChart)
  have hFT : FreeStronglyGoodTangentModule.{u} := freeStronglyGoodTangentModule_of_span_on_off tangentModuleSpannedByForms_holds tangentModuleStronglyGoodOnBoundary_holds tangentModuleStronglyGoodOffBoundary_holds
  exact foliationReductionAnyRankOpenCharts_of_zariskiOrbifoldChartsExistRadicalInAlgClosed
    (zariskiOrbifoldChartsExistRadicalInAlgClosed_of_existsCompatibleTopKummerChartsOfRadical kummerAutomorphismFixingPointIsTrivial integralClosureFractionField integralClosureGaloisStable integralClosureSmoothOffDivisor_holds dominatesVanishingLocusIffEquationMemPrime_holds
      PrincipalizationRule.existsGoodPrincipalizationRule hTLR h3a hFT interSubfield_fg_localRings_of_galoisStable valuationRing_dominates_interSubfield_member
      (kummerQuotientModelSeparated_of_resolvedLocalRingsSmoothStableCover (resolvedLocalRingsSmoothStableCover_of_generatorsSnc generatorsSncOnChart)) interSubfield_dominates_localRing_of_member interSubfield_member_eq_localRing_offCentre kummerPieceIsFaithfulAbelianQuotient stronglyGoodOffBoundaryOnKummerChart_holds)

end Foliation.AllRanks.Global.Assembly

namespace Foliation.AllRanks.Global.Assembly

theorem foliationReductionAnyRankOpenCharts_holds : Statement.FoliationReductionAnyRankOpenCharts.{u} :=
  foliationReductionAnyRankOpenCharts_of_leafStatements ListedStructures.listedStructuresGlue_forall

theorem foliationReductionAnyRankSingularLocusOpenCharts_holds : Statement.FoliationReductionAnyRankSingularLocusOpenCharts.{u} :=
  foliationReductionAnyRankSingularLocusOpenCharts_of_leaves foliationReductionAnyRankOpenCharts_holds regularPointIsSmooth_holds singularLocusIsClosed_holds
    regularPointIsFreeStronglyGood_holds

theorem foliationReductionAnyRankBadLocusOpenCharts_of_badClosedSt (hBC : BadLocusIsClosed.{u}) : Statement.FoliationReductionAnyRankBadLocusOpenCharts.{u} :=
  foliationReductionAnyRankBadLocusOpenCharts_of_leaves foliationReductionAnyRankOpenCharts_holds regularPointIsSmooth_holds hBC functionFieldDerivationsFinite

theorem foliationReductionAnyRankBadLocusOpenCharts_holds : Statement.FoliationReductionAnyRankBadLocusOpenCharts.{u} :=
  foliationReductionAnyRankBadLocusOpenCharts_of_badClosedSt badLocus_isClosed

end Foliation.AllRanks.Global.Assembly
