import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.FieldSubalgebraReduction
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ValuationVarietyAxioms
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.StableSncModel
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u
theorem cutProperty_of_isAlgClosed (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] :
    Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.CutConsequencesOfHorizontal g.vE := by
  haveI : IsAlgClosed g.Eb := g.ground.1
  haveI : CharP g.Eb p := charP_of_injective_algebraMap (algebraMap kk g.Eb).injective p
  have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization g.Eb p 0
  exact @Desingularization.SemistableReduction.LevelSubrings.FieldSubalgebra.of_field_case g.Eb _ g.vE _ _ _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g) (Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties g.Eb p 0 hE)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.consequencesOfCut g.Eb p 0 hE)
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
