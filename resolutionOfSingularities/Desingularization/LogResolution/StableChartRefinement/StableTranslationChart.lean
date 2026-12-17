import Desingularization.LogResolution.StableChartRefinement.StabilizingChartCorankZero
import Desingularization.LogResolution.StableChartRefinement.ScaledCoeffsIntegral
import Desingularization.LogResolution.StableChartRefinement.FormalFlowRadius
import Desingularization.LogResolution.StableChartRefinement.ChartValuationBounds
import Desingularization.LogResolution.StableChartRefinement.RescaledExpansion
import Desingularization.LogResolution.StableChartRefinement.HenselizationInProductCharts
import Desingularization.LogResolution.StableChartRefinement.NormValuationBounds
import Desingularization.LogResolution.StableChartRefinement.GaussTupleHeadTail
import Desingularization.LogResolution.ValuationCharts.TrivialValuationExtension
import Desingularization.LogResolution.StableChartRefinement.GaussTuplePermutation
import Desingularization.LogResolution.StableChartRefinement.TorusInvariantField
import Desingularization.LogResolution.StableChartRefinement.StabilizingChartInduction
import Desingularization.LogResolution.StableChartRefinement.TranslationFromCoordinates
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
import Desingularization.LogResolution.StableChartRefinement.FlowGaussExtension
import Desingularization.LogResolution.StableChartRefinement.CoordinateTranslation
import Desingularization.LogResolution.HahnFieldEmbeddings.FamilyExtension
import Desingularization.LogResolution.HahnFieldEmbeddings.LargeHahnField
import Desingularization.LogResolution.StableTranslationCharts.StableChartDescentAllGrounds
universe u
namespace Desingularization.LogResolution.PushedBall

theorem stabilizingChartTheorem_corankZero_hahn : StabilizingChartTheoremCorankZeroHahn.{u} := by
  intro k κ _ _ _ _ _ p _ _ hrk
  obtain ⟨hB, hC⟩ := Desingularization.LogResolution.AdditiveWords.hahnFieldIsLargeComplete k κ p hrk
  have := hC
  haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hw : ∀ c : k, c ≠ 0 → normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) (algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c) = 1 := fun c hc =>
    NNReal.eq (by simpa using hB.triv c hc)
  exact stabilizingChartTheoremCorankZero_of_torusInvariant k _ (formalFlowRadiusProperties_of_existsChartExpNegEpsEqOne k _ (existsChartExpNegEpsEqOne k _)) (scaledCoeffsIntegralOfStable k _) existsScaledCoeffUnitOfMonomialWitness
    (HahnFieldRefinements.existsStableRefinementOfCorankZero_of_isLargeHahnField hB) (stabilityProperties hw) (torusInvariant_isGaussExtension hw)

def StableTranslationChartOfInduction : Prop := Desingularization.LogResolution.AdditiveWords.StandingHypotheses.{u} fun k κ _ _ _ p => ∀ [Fact p.Prime] [CharP k p], IsLargeHahnField k (Desingularization.AbsorbingWords.RealHahnSeries κ) →
  StabilizingChartTheorem k (Desingularization.AbsorbingWords.RealHahnSeries κ) → FormalFlowRadiusProperties k (Desingularization.AbsorbingWords.RealHahnSeries κ) → FamiliesExtend k (Desingularization.AbsorbingWords.RealHahnSeries κ) → FlowExtendsToGaussExtension k (Desingularization.AbsorbingWords.RealHahnSeries κ) →
  ExistsTranslationOfCoordinateTranslation k (Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.LogResolution.StableCharts.ExistsStableTranslationChart k (Desingularization.AbsorbingWords.RealHahnSeries κ)

theorem existsStableTranslationChart_of_corankSucc_of_induction (hStep : StabilizingChartTheoremCorankSuccHahn.{u}) (hStableChartOfInduction : StableTranslationChartOfInduction.{u}) : Desingularization.LogResolution.StableCharts.ExistsStableTranslationChartOverAllGrounds.{u} := by
  intro k κ _ _ _ _ _ p _ _ hrk
  obtain ⟨hB, hC⟩ := Desingularization.LogResolution.AdditiveWords.hahnFieldIsLargeComplete k κ p hrk
  have := hC
  haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  exact hStableChartOfInduction k κ p hrk hB (stabilizingChartTheorem_realHahnSeries stabilizingChartTheorem_corankZero_hahn hStep k κ p hrk) (formalFlowRadiusProperties_of_existsChartExpNegEpsEqOne k _ (existsChartExpNegEpsEqOne k _))
    (Desingularization.LogResolution.AdditiveWords.familiesExtend k _) (flowExtendsToGaussExtension k _) (existsTranslationOfCoordinateTranslation k _)

end Desingularization.LogResolution.PushedBall
