import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.FlowStabilizationAppendSingleton
import Desingularization.SemistableReduction.StableCharts.InductionDatumAppend
import Desingularization.SemistableReduction.StableCharts.DeformationMap
import Desingularization.SemistableReduction.StableCharts.CenterSubalgebraSupAdjoin
import Desingularization.SemistableReduction.StableCharts.PushedInductionData
import Desingularization.SemistableReduction.PushedTowers.TowerPushforward
import Desingularization.SemistableReduction.PushedTowers.StableChartOverExtendedField
import Desingularization.SemistableReduction.PushedTowers.TightTranslation
import Desingularization.SemistableReduction.PushedTowers.NonTightTranslationBallMoves
import Desingularization.SemistableReduction.PushedTowers.BallMoveTransferOfSum
import Desingularization.SemistableReduction.PushedTowers.CoordinateSeriesEvaluation
import Desingularization.SemistableReduction.PushedTowers.ToricRefinementForAxes
import Desingularization.SemistableReduction.PushedTowers.ToricRefinementChains
import Desingularization.SemistableReduction.PushedTowers.PushedFieldCoordinatesOfTorus
import Desingularization.SemistableReduction.PushedTowers.IsometryConjugation
import Desingularization.SemistableReduction.PushedTowers.TransportedSeriesOfFormalFlow
import Desingularization.SemistableReduction.PushedTowers.TorusStabilityOfLaterVariables
import Desingularization.SemistableReduction.StableCharts.StableChartInduction
import Desingularization.SemistableReduction.StableCharts.BallLiftingGaussExtension
import Desingularization.SemistableReduction.StableCharts.PushedValuationExistence
import Desingularization.SemistableReduction.StableCharts.CoordinateSeriesExtension
import Desingularization.SemistableReduction.StableCharts.ToricRefinementScaledCoeffs
import Desingularization.SemistableReduction.StableCharts.UnitBallCriterion
import Desingularization.SemistableReduction.StableCharts.ToricRefinementPointExtension
import Desingularization.SemistableReduction.StableCharts.ScaledCoefficientStability
import Desingularization.SemistableReduction.StableCharts.CoordinateFamilyNotTight
import Desingularization.SemistableReduction.StableCharts.CoordinateFamilyTransportExistence
import Desingularization.SemistableReduction.StableCharts.TorusCompositeStability
import Desingularization.SemistableReduction.EquivariantFamilies.StartFamily
import Desingularization.SemistableReduction.GoodOpenLoci.CorankInductionChart
import Desingularization.SemistableReduction.GoodOpenLoci.FlowConfigurationAdjoin
import Desingularization.SemistableReduction.GoodOpenLoci.NonTightLetterTower
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace FlowStabilization
open Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum Desingularization.SemistableReduction.FormalFlows.ChartOfCorankInduction

section
variable {k κ : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field κ] [Algebra k κ] [IsAlgClosed κ]

theorem flowStabilizationCorankSucc_of_chartOfCorankInduction (hExistsChartOfCorankInduction : ExistsChartOfCorankInduction.{u}) (hTP : ExistsTowerOfNonTightLetters k κ) (hExistsInductionDatum : ExistsInductionDatumAtPushedValuation k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hExistsLaterInductionDatum : ExistsLaterInductionDatum k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hStableChartAtExtendedField : StableChartAtExtendedField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hTightTranslationRing : TightTranslationRingConditions k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hNonTightBallMoves : NonTightTranslationBallMoves k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hTo : ExistsToricRefinementForAxes k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hPreservedByToricRefinements : PreservedByToricRefinements k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hBack : ExistsDescentChartOfLaterExtension.{u})
    (hFamExt : FamiliesExtendToGaussExtensions k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hAxisFacts : FormalFlowRadiusProperties k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hAxisExt : FormalFlowExtendsToGauss k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hTorStab : StableAtOfTorusComposite k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hTorELU : TorusInvariantGaussAndLocalMonomialization k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hrk : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite Set.univ) : FlowStabilizationCorankSucc k (Desingularization.AbsorbingWords.RealHahnSeries κ) := by
  intro c hrec p _ _ _ _ _ hB K₀ j T hE hAI hHasLocalMonomialization hV hF hcor N a hN ha n St M hM htr g hg A hA Ψ hΨ
  have hS : FlowStabilizationCorankSucc.InductionDatumCondition K₀ T a := ⟨hE, hAI, hHasLocalMonomialization, hV, hF, hN, ha⟩
  have hC : FlowStabilizationCorankSucc.AmbientDataCondition K₀ T a M g A Ψ := ⟨hM, htr, hg, hA, hΨ⟩
  obtain ⟨j', T', n', St', t₀, j₀, ⟨sd⟩, ⟨ω, hω, hωs, hωf⟩, hS', hcor', M', A', Ψ', hC', hback⟩ :=
    exists_flowConfiguration_with_invariant_semiInvariant_unit EquivariantActions.exists_start_family_gauss_over_field hFamExt hAxisExt hAxisFacts hTorELU hTorStab hrk p hB St hS (by omega) hC
  exact hback (hExistsChartOfCorankInduction hTP hExistsInductionDatum hExistsLaterInductionDatum hStableChartAtExtendedField hTightTranslationRing hNonTightBallMoves hTo hPreservedByToricRefinements PushedValuationExistence.ballLiftingToGaussExtension hBack hAxisExt hAxisFacts hTorELU hrk hrec p hB
    St' t₀ j₀ sd ω hω hωs hωf hS' (hcor'.trans hcor) hC')

end

theorem flowStabilizationCorankSuccHahn_of_chartOfCorankInduction (hExistsChartOfCorankInduction : ExistsChartOfCorankInduction.{u})
    (hExistsInductionDatum : Desingularization.SemistableReduction.EquivariantActions.UnderStandingHypotheses.{u} fun k κ _ _ _ _ => ExistsInductionDatumAtPushedValuation k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hExistsLaterInductionDatum : Desingularization.SemistableReduction.EquivariantActions.UnderStandingHypotheses.{u} fun k κ _ _ _ _ => ExistsLaterInductionDatum k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hBack : ExistsDescentChartOfLaterExtension.{u}) (hTow : ExistsTowerWithRadiusBound.{u}) :
    FlowStabilizationCorankSuccHahn.{u} := by
  intro k κ _ _ _ _ _ p _ _ hrk
  obtain ⟨hB, hC⟩ := Desingularization.SemistableReduction.EquivariantActions.largeAndComplete k κ p hrk
  have := hC
  haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hw : ∀ c : k, c ≠ 0 → normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) (algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c) = 1 := fun c hc =>
    NNReal.eq (by simpa using hB.triv c hc)
  have hFE : FamiliesExtendToGaussExtensions k (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.SemistableReduction.EquivariantActions.familiesExtendToGaussExtensions k _
  have hStabilityCriteriaHold : StabilityCriteriaHold k (Desingularization.AbsorbingWords.RealHahnSeries κ) := stabilityCriteriaHold_of_valuation_algebraMap_eq_one hw
  have hAF : FormalFlowRadiusProperties k (Desingularization.AbsorbingWords.RealHahnSeries κ) := formalFlowRadiusProperties k _ (existsChartExpNegEpsOneOfNotPosCorank k _)
  have hFormalFlowExtendsToGauss : FormalFlowExtendsToGauss k (Desingularization.AbsorbingWords.RealHahnSeries κ) := formalFlowExtendsToGauss k _
  have hTorusInvGaussLocalMonom : TorusInvariantGaussAndLocalMonomialization k (Desingularization.AbsorbingWords.RealHahnSeries κ) := torusInvariantGaussAndLocalMonomialization_of_perfectBaseField hw
  have hAL : HasSumCoordinateSeriesLetterExtension k (Desingularization.AbsorbingWords.RealHahnSeries κ) := hasSumCoordinateSeriesLetterExtension
  exact flowStabilizationCorankSucc_of_chartOfCorankInduction hExistsChartOfCorankInduction (existsTowerOfNonTightLetters_of_tower hrk hTow PushedValuationExistence.existsPushedValuation (existsLetterOfCoordinateFamilyNotTight k _) hAF hTorusInvGaussLocalMonom)
    (hExistsInductionDatum k κ p hrk) (hExistsLaterInductionDatum k κ p hrk) (stableChartAtExtendedField hFE hStabilityCriteriaHold)
    (tightTranslationRingConditions hFormalFlowExtendsToGauss hAF (scaledCoeffsInChartOfStable_of_isUltrametricDist k _) hasUnitScaledCoeffOfMonomialWitness)
    (nonTightTranslationBallMoves_of_ballMoveTransfer k _ (ballMoveTransfer_true_of_hasSumCoordinateSeries hAL) (ballMoveTransfer_false_of_hasSumCoordinateSeries hAL) scaledCoeffsInChartIffBall)
    (existsToricRefinementForAxes k _ scaledCoeffsInChartIffBall (ringAlphaBetaOfToricRefinement k _) (pointsExtendToToricRefinement_of_perfectBaseField hw)) (preservedByToricRefinements_of_stabilityCriteriaHold hStabilityCriteriaHold (ringAlphaBetaOfToricRefinement k _))
    hBack hFE hAF hFormalFlowExtendsToGauss (stableAtOfTorusComposite k _) hTorusInvGaussLocalMonom hrk

end FlowStabilization
end Desingularization.SemistableReduction.FormalFlows
