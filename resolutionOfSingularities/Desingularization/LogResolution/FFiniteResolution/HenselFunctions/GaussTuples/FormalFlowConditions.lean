import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.GaussTuples.LocalUniformizationInduction
import Desingularization.LogResolution.StableChartRefinement.StableTranslationChartOfCorankSucc
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.GaussTuples.RefinementAfterPush
import Desingularization.LogResolution.AdjoinedVariables.FlowConfigurationAppend
import Desingularization.LogResolution.HahnFieldEmbeddings.GaussStartVariable
import Desingularization.LogResolution.AdjoinedVariables.CorankSuccessorOutput
import Desingularization.LogResolution.AdjoinedVariables.PushedTower
import Desingularization.LogResolution.StableChartRefinement.ChartDescentOfShiftedDynamics
import Desingularization.LogResolution.PushedValuations.PushedChartConditions
import Desingularization.LogResolution.PushedValuations.TightTranslation
import Desingularization.LogResolution.PushedValuations.BallConditions
import Desingularization.LogResolution.PushedValuations.FlowTranslateTransferInBall
import Desingularization.LogResolution.PushedValuations.CenterRingCoefficients
import Desingularization.LogResolution.PushedValuations.ToricHypotheses
import Desingularization.LogResolution.PushedValuations.ToricRefinementChain
import Desingularization.LogResolution.StableChartRefinement.EntireFlowLetter
import Desingularization.LogResolution.StableChartRefinement.CoordinateRingLetterEvaluation
import Desingularization.LogResolution.StableChartRefinement.RingFormBallForm
import Desingularization.LogResolution.StableChartRefinement.ToricRefinementCoefficients
import Desingularization.LogResolution.StableChartRefinement.ScaledCoeffsIntegral
import Desingularization.LogResolution.StableChartRefinement.RescaledExpansion
open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization

open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.PushedRefinement Desingularization.LogResolution.PushedBall.StabilizingChartTheoremCorankSucc Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords

theorem standingHypotheses_formalFlowConditions : (StandingHypotheses.{u} fun k κ _ _ _ _ => FlowFamilyIsEntireLetter k (Desingularization.AbsorbingWords.RealHahnSeries κ)) ∧
    (StandingHypotheses.{u} fun k κ _ _ _ _ => ChartConditionsFromPushedChart k (Desingularization.AbsorbingWords.RealHahnSeries κ)) ∧ (StandingHypotheses.{u} fun k κ _ _ _ _ => RingConditionsOfTightTranslation k (Desingularization.AbsorbingWords.RealHahnSeries κ)) ∧
    (StandingHypotheses.{u} fun k κ _ _ _ _ => BallConditionsOfLooseTranslation k (Desingularization.AbsorbingWords.RealHahnSeries κ)) ∧ (StandingHypotheses.{u} fun k κ _ _ _ _ => ExistsToricRefinementRingConditions k (Desingularization.AbsorbingWords.RealHahnSeries κ)) ∧
    (StandingHypotheses.{u} fun k κ _ _ _ _ => ToricRefinementPreservesChart k (Desingularization.AbsorbingWords.RealHahnSeries κ)) ∧ (StandingHypotheses.{u} fun k κ _ _ _ _ => FamiliesExtend k (Desingularization.AbsorbingWords.RealHahnSeries κ)) ∧
    (StandingHypotheses.{u} fun k κ _ _ _ _ => FormalFlowRadiusProperties k (Desingularization.AbsorbingWords.RealHahnSeries κ)) ∧ (StandingHypotheses.{u} fun k κ _ _ _ _ => FlowExtendsToGaussExtension k (Desingularization.AbsorbingWords.RealHahnSeries κ)) ∧
    (StandingHypotheses.{u} fun k κ _ _ _ _ => TorusStability k (Desingularization.AbsorbingWords.RealHahnSeries κ)) ∧ (StandingHypotheses.{u} fun k κ _ _ _ _ => TorusInvariantIsGaussExtension k (Desingularization.AbsorbingWords.RealHahnSeries κ)) := by
  have hAmb : ∀ (k κ : Type u) [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] [Field κ] [Algebra k κ] [IsAlgClosed κ] (p : ℕ)
      [Fact p.Prime] [CharP k p], Cardinal.aleph0 < Cardinal.mk κ →
      FlowFamilyIsEntireLetter k (Desingularization.AbsorbingWords.RealHahnSeries κ) ∧ ChartConditionsFromPushedChart k (Desingularization.AbsorbingWords.RealHahnSeries κ) ∧ RingConditionsOfTightTranslation k (Desingularization.AbsorbingWords.RealHahnSeries κ) ∧ BallConditionsOfLooseTranslation k (Desingularization.AbsorbingWords.RealHahnSeries κ) ∧
      ExistsToricRefinementRingConditions k (Desingularization.AbsorbingWords.RealHahnSeries κ) ∧ ToricRefinementPreservesChart k (Desingularization.AbsorbingWords.RealHahnSeries κ) ∧ FamiliesExtend k (Desingularization.AbsorbingWords.RealHahnSeries κ) ∧ FormalFlowRadiusProperties k (Desingularization.AbsorbingWords.RealHahnSeries κ) ∧
      FlowExtendsToGaussExtension k (Desingularization.AbsorbingWords.RealHahnSeries κ) ∧ TorusStability k (Desingularization.AbsorbingWords.RealHahnSeries κ) ∧ TorusInvariantIsGaussExtension k (Desingularization.AbsorbingWords.RealHahnSeries κ) := by
    intro k κ _ _ _ _ _ p _ _ hrk
    obtain ⟨hB, hC⟩ := hahnFieldIsLargeComplete k κ p hrk
    have := hC
    haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
    have hw : ∀ c : k, c ≠ 0 → normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) (algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c) = 1 := fun c hc =>
      NNReal.eq (by simpa using hB.triv c hc)
    have hFE : FamiliesExtend k (Desingularization.AbsorbingWords.RealHahnSeries κ) := familiesExtend k _
    have hStabilityProperties : StabilityProperties k (Desingularization.AbsorbingWords.RealHahnSeries κ) := stabilityProperties hw
    have hAF : FormalFlowRadiusProperties k (Desingularization.AbsorbingWords.RealHahnSeries κ) := formalFlowRadiusProperties_of_existsChartExpNegEpsEqOne k _ (existsChartExpNegEpsEqOne k _)
    have hFlowExtendsToGaussExtension : FlowExtendsToGaussExtension k (Desingularization.AbsorbingWords.RealHahnSeries κ) := flowExtendsToGaussExtension k _
    have hTorusInvariantIsGaussExtension : TorusInvariantIsGaussExtension k (Desingularization.AbsorbingWords.RealHahnSeries κ) := torusInvariant_isGaussExtension hw
    have hAL : FlowLetterEvalAtAdmissiblePoint k (Desingularization.AbsorbingWords.RealHahnSeries κ) := flowLetterEvalAtAdmissiblePoint
    exact ⟨flowFamilyIsEntireLetter k _, chartConditionsFromPushedChart_of_familiesExtend hFE hStabilityProperties,
      ringConditionsOfTightTranslation_of_flowExtends hFlowExtendsToGaussExtension hAF (scaledCoeffsIntegralOfStable k _) existsScaledCoeffUnitOfMonomialWitness,
      ballConditions_of_flowTranslateTransfer k _ (flowTranslateTransfer_true_of_flowLetterEval hAL) (flowTranslateTransfer_false_of_flowLetterEval hAL) ringFormIffBallForm_of_isUltrametricDist,
      existsToricRefinementRingConditions_of_ringFormIffBallForm k _ ringFormIffBallForm_of_isUltrametricDist (scaledCoeffsOfToricRefinement k _) (pointsExtendToToricRefinement hw),
      toricRefinementPreservesChart_of_stabilityProperties hStabilityProperties (scaledCoeffsOfToricRefinement k _),
      hFE, hAF, hFlowExtendsToGaussExtension, torusStability k _, hTorusInvariantIsGaussExtension⟩
  exact ⟨fun k κ _ _ _ _ _ p _ _ h => (hAmb k κ p h).1,
    fun k κ _ _ _ _ _ p _ _ h => (hAmb k κ p h).2.1,
    fun k κ _ _ _ _ _ p _ _ h => (hAmb k κ p h).2.2.1,
    fun k κ _ _ _ _ _ p _ _ h => (hAmb k κ p h).2.2.2.1,
    fun k κ _ _ _ _ _ p _ _ h => (hAmb k κ p h).2.2.2.2.1,
    fun k κ _ _ _ _ _ p _ _ h => (hAmb k κ p h).2.2.2.2.2.1,
    fun k κ _ _ _ _ _ p _ _ h => (hAmb k κ p h).2.2.2.2.2.2.1,
    fun k κ _ _ _ _ _ p _ _ h => (hAmb k κ p h).2.2.2.2.2.2.2.1,
    fun k κ _ _ _ _ _ p _ _ h => (hAmb k κ p h).2.2.2.2.2.2.2.2.1,
    fun k κ _ _ _ _ _ p _ _ h => (hAmb k κ p h).2.2.2.2.2.2.2.2.2.1,
    fun k κ _ _ _ _ _ p _ _ h => (hAmb k κ p h).2.2.2.2.2.2.2.2.2.2⟩

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization
