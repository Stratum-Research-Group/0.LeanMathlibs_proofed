import Desingularization.LogResolution.StableChartRefinement.FirstChartOfTowers
import Desingularization.LogResolution.StableChartRefinement.ChartPointTowerExistence
import Desingularization.LogResolution.HahnFieldEmbeddings.LargeHahnField
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
import Desingularization.LogResolution.StableChartRefinement.LeadingTermLetterExtension
import Desingularization.LogResolution.StableChartRefinement.DenseValueGroup
import Desingularization.LogResolution.StableChartRefinement.ToricRefinementTower
import Desingularization.LogResolution.AdjoinedVariables.ShiftLetterData
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords

theorem existsChartPointTower_realHahnSeries : StandingHypotheses.{u} fun k κ _ _ _ _ => ExistsChartPointTower k (Desingularization.AbsorbingWords.RealHahnSeries κ) := by
  intro k κ _ _ _ _ _ p _ _ hinf
  obtain ⟨-, hcomp⟩ := hahnFieldIsLargeComplete.{u} k κ p hinf
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have := hcomp
  exact existsChartPointTower (henselizationInProductCharts k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (valueGroupDense k (Desingularization.AbsorbingWords.RealHahnSeries κ))

theorem existsTowerWithRadiusBound_of_existsInverseLetterPair (hT : ExistsInverseAdditiveLetterPair.{u}) : ExistsTowerWithRadiusBound.{u} := by
  intro k κ _ _ _ _ _ p _ _ hinf κg K hV hHasLocalMonomialization hF hPC N a ha n FF hG t₀ j₀ sd ω hω hωs hωf nA ℓA hℓA A hA S₁ hS₁ ρ₀ hρ₀ D hD
  obtain ⟨hB, hcomp⟩ := hahnFieldIsLargeComplete.{u} k κ p hinf
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have := hcomp
  obtain ⟨e, Θ, Θi, ⟨hTH⟩, hfix⟩ := DominatingCharts.exists_shiftLetterData_of_existsInverseAdditiveLetterPair hT p hinf K hV hF a ha FF hG t₀ j₀ sd ω hω hωs hωf
  exact ChartTower.exists_firstChart_forall_exists_chartTower p hB (existsChartPointTower_realHahnSeries k κ p hinf) leadingTermTrivialLetterExtends (henselizationInProductCharts k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (valueGroupDense k (Desingularization.AbsorbingWords.RealHahnSeries κ)) K hV hHasLocalMonomialization hF hPC a ha FF hG ℓA hℓA Θ Θi hTH
    (fun {e'} Θ' Θi' => ∀ f : K, (∀ t, (FF t).IsSemiInvariant f) → (FF t₀).g f = f → ∀ P (s : Fin e' → Desingularization.AbsorbingWords.RealHahnSeries κ),
      PreservesValuation (normValuation _) P → (∀ i, ‖s i‖ ≤ 1) → Θ'.act P s f = P f ∧ Θi'.act P s f = P f) hfix A hA S₁ hS₁ ρ₀ hρ₀ D hD

end Desingularization.LogResolution.PushedBall
