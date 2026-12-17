import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.SmallLevelDescent
import Desingularization.SemistableReduction.FormDescent.ChartFormDescent.ChartFormDescent
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

theorem semistableChartDataDescends_of_levelDescents (hd : SmallFormsUnderDirected.{u}) (hc : ExistsCommonSmallLevelUnder.{u}) (h3 : VarietyLevelDescends.{u}) (h4 : IdealLevelDescends.{u}) (h5 : SemistableLogChartDescends.{u}) :
    SemistableChartDataDescendsToCommonSubfield.{u} := by
  intro p _ kk _ _ _ g _ h K _ _ X 𝔱 L₀ L F₁ _ hV hI hlev hU hD
  have key : ∀ i, EventuallyAmongSmallFormsUnder (L i) (F₁ i) fun F => SemistableChartData F (X i) (𝔱 i) := fun i =>
    (h3 kk g (K i) (L i) (F₁ i) (X i) (hU i) (hV i) (hD i).1).and hd
      ((h4 kk g (K i) (L i) (F₁ i) (X i) (𝔱 i) (hU i) (hV i) (hI i) (hD i).1 (hD i).2.1).and hd
        (eventually_hasSemistableLogChartCover hd h5 (hU i) (hD i).2.2))
  choose F₂ h1 h2 h3' using key
  obtain ⟨F₀', F, hle, hl, hu, hϖ⟩ := hc kk g h K L₀ L F₂ hlev h2
  refine ⟨F₀', F, fun i => le_trans (h1 i) (hle i), hl, fun i => h3' i (F i) (hle i) (hu i) ?_⟩
  have e1 : (F i).ϖ = F₀'.ϖ := by rw [← hl i]
  have e2 : (L i).ϖ = L₀.ϖ := by rw [← hlev i]
  rw [e1, e2, hϖ]

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
