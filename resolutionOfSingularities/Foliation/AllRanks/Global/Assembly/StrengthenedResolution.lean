import Foliation.AllRanks.Global.Assembly.ReductionUnconditional
import Foliation.AllRanks.Global.Assembly.TrivialStabilisersOffBoundary
import Foliation.AllRanks.Global.Assembly.KummerPieceFaithfulQuotient
import Foliation.AllRanks.Global.Assembly.StrengthenedChartLayerAssembly
import Foliation.AllRanks.Global.Assembly.StrengthenedChartsToSchemes
import Foliation.AllRanks.Global.Assembly.StrengthenedHypothesisFree

universe u

namespace Foliation.AllRanks.Global.Assembly

theorem kummerAutomorphismFixingPointIsTrivial : KummerAutomorphismFixingPointIsTrivial.{u} := by
  intro k E _ _ _ _ _ K F sX s1 AX π A1 A f L hTC hfrac Bq hDB hBL hBfg hB p hp hfp σ hσ
  exact aut_fixes_chart_of_maps_maximal k E K F sX s1 AX π A1 A f L hTC hfrac Bq hDB hBL hBfg hB p hp hfp σ hσ

theorem foliationReductionAnyRankWithFreeAction_of_listedStructuresGlue
    (hP4 : ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
      (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K), ListedStructures.ListedStructuresGlue K F X π) :
    Statement.FoliationReductionAnyRankWithFreeAction.{u} := by

  have hL : ExistsListedPieceInEverySetting.{u} := existsListedPieceInEverySetting_of_adaptedLemmas_gRho
    (fun _ _ _ _ _ K F X π => EtaleSpreading.adaptedNbhdExists K F X π)
    (fun _ _ _ _ _ K F X π => EtaleSpreading.adaptedPoints_inheritData K F X π)
    (fun _ _ _ _ _ K F X π => EtaleSpreading.adaptedPreGood K F X π) hP4

  have h7 : ResolvedLocalRingsSmoothStableCover.{u} := resolvedLocalRingsSmoothStableCover_of_generatorsSnc generatorsSncOnChart

  have hTLR : ExistsCompatibleTopKummerChartsOfRadical.{u} :=
    existsCompatibleTopKummerChartsOfRadical_of_steps (foliationSettingOfRadicalIdeal_of_isFreeSGTangentAtIffIsFreeStronglyGoodAt isFreeSGTangentAtIffIsFreeStronglyGoodAt) (existsNormalizedBlowupFrame_of_unitLocusIsAdapted_genericPointIsStronglyVeryGood unitLocusIsAdapted_holds genericPointIsStronglyVeryGood) hL
      normalizedBlowupModelIsCompleteNormal exists_topChart_cover trivAffine_kummerChart_compatible

  have hE : FaithfulAbelianOrbifoldChartsExistRadicalInAlgClosed.{u} :=
    faithfulAbelianOrbifoldChartsExistRadicalInAlgClosed_of_existsCompatibleTopKummerChartsOfRadical kummerAutomorphismFixingPointIsTrivial integralClosureFractionField integralClosureGaloisStable integralClosureSmoothOffDivisor_holds dominatesVanishingLocusIffEquationMemPrime_holds
      PrincipalizationRule.existsGoodPrincipalizationRule hTLR (principalizedResolutionProperties_of_smoothStableCover h7)
      (freeStronglyGoodTangentModule_of_span_on_off tangentModuleSpannedByForms_holds tangentModuleStronglyGoodOnBoundary_holds tangentModuleStronglyGoodOffBoundary_holds)
      interSubfield_fg_localRings_of_galoisStable valuationRing_dominates_interSubfield_member (kummerQuotientModelSeparated_of_resolvedLocalRingsSmoothStableCover h7) interSubfield_dominates_localRing_of_member
      interSubfield_member_eq_localRing_offCentre kummerPieceIsFaithfulAbelianQuotient stronglyGoodOffBoundaryOnKummerChart_holds
  exact foliationReductionAnyRankWithFreeAction_of_faithfulAbelianOrbifoldChartsExistRadicalInAlgClosed hE

end Foliation.AllRanks.Global.Assembly

namespace Foliation.AllRanks.Global.Assembly

theorem foliationReductionAnyRankWithFreeAction_holds : Statement.FoliationReductionAnyRankWithFreeAction.{u} :=
  foliationReductionAnyRankWithFreeAction_of_listedStructuresGlue ListedStructures.listedStructuresGlue_forall

theorem foliationReductionAnyRankSingularLocusWithFreeAction_holds : Statement.FoliationReductionAnyRankSingularLocusWithFreeAction.{u} :=
  foliationReductionAnyRankSingularLocusWithFreeAction_of_leaves foliationReductionAnyRankWithFreeAction_holds regularPointIsSmooth_holds singularLocusIsClosed_holds
    regularPointIsFreeStronglyGood_holds

theorem foliationReductionAnyRankBadLocusWithFreeAction_of_badLocus_isClosed (hBC : BadLocusIsClosed.{u}) : Statement.FoliationReductionAnyRankBadLocusWithFreeAction.{u} :=
  foliationReductionAnyRankBadLocusWithFreeAction_of_leaves foliationReductionAnyRankWithFreeAction_holds regularPointIsSmooth_holds hBC functionFieldDerivationsFinite

theorem foliationReductionAnyRankBadLocusWithFreeAction_holds : Statement.FoliationReductionAnyRankBadLocusWithFreeAction.{u} :=
  foliationReductionAnyRankBadLocusWithFreeAction_of_badLocus_isClosed badLocus_isClosed

end Foliation.AllRanks.Global.Assembly
