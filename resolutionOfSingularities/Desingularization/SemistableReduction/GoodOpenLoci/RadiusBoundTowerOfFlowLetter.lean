import Desingularization.SemistableReduction.StableCharts.ChartTowerDataOverMonomialChart
import Desingularization.SemistableReduction.StableCharts.LetterTowerOfHenselization
import Desingularization.SemistableReduction.EquivariantFamilies.LargeCompleteField
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
import Desingularization.SemistableReduction.StableCharts.LetterExtensionAlgClosed
import Desingularization.SemistableReduction.StableCharts.HenselizationInProductCharts
import Desingularization.SemistableReduction.StableCharts.DenseValueGroup
import Desingularization.SemistableReduction.StableCharts.GroupFamilyTowers
import Desingularization.SemistableReduction.GoodOpenLoci.InvariantPushAction
open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.FormalFlows

open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions Desingularization.AbsorbingWords

theorem existsLetterTower_realHahnSeries : UnderStandingHypotheses.{u} fun k κ _ _ _ _ => ExistsLetterTower k (Desingularization.AbsorbingWords.RealHahnSeries κ) := by
  intro k κ _ _ _ _ _ p _ _ hinf
  obtain ⟨-, hcomp⟩ := largeAndComplete.{u} k κ p hinf
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have := hcomp
  exact existsLetterTower_of_henselizationInProductCharts (henselizationInProductCharts_of_isAlgClosed k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (denseValueGroup k (Desingularization.AbsorbingWords.RealHahnSeries κ))

theorem existsTowerWithRadiusBound_of_existsEquivariantFlowLetter (hT : ExistsEquivariantFlowLetter.{u}) : ExistsTowerWithRadiusBound.{u} := by
  intro k κ _ _ _ _ _ p _ _ hinf K hV hHasLocalMonomialization hF hPC N a ha n FF hG t₀ j₀ sd ω hω hωs hωf nA ℓA hℓA
    A hA S₁ hS₁ ρ₀ hρ₀ D hD
  obtain ⟨hB, hcomp⟩ := largeAndComplete.{u} k κ p hinf
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have := hcomp
  obtain ⟨e, Θ, Θi, ⟨hTH⟩, hfix⟩ :=
    DominatingCharts.exists_thetaPushAxioms_act_eq_of_invariant hT p hinf K hV a ha FF hG t₀ j₀ sd ω hω hωs hωf
  exact ChartTowerExistence.exists_monomialChart_forall_exists_chartTowerData p hB (existsLetterTower_realHahnSeries k κ p hinf) existsLetterExtension_of_isAlgClosed (henselizationInProductCharts_of_isAlgClosed k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (denseValueGroup k (Desingularization.AbsorbingWords.RealHahnSeries κ)) K hV hHasLocalMonomialization hF hPC a ha FF hG ℓA hℓA Θ Θi hTH
    (fun {e'} Θ' Θi' => ∀ f : K, (∀ t, (FF t).MulByParameterField f) → (FF t₀).g f = f →
      ∀ P (s : Fin e' → Desingularization.AbsorbingWords.RealHahnSeries κ),
      IsOverValuation (normValuation _) P → (∀ i, ‖s i‖ ≤ 1) → Θ'.act P s f = P f ∧ Θi'.act P s f = P f)
    hfix A hA S₁ hS₁ ρ₀ hρ₀ D hD

end Desingularization.SemistableReduction.FormalFlows
