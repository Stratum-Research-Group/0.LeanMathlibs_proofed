import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.MixedCharResolutionReduction
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.ChartRingsInField.MonomialDivisor
import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.FormDescent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ChartAxioms.LogChartStructure
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

theorem divisorOfMonomialIsMonomial_of_comap_eq {kk : Type u} [Field kk] (g : RankOneBase kk) {Ω : Type u} [Field Ω] [Algebra g.Eb Ω] [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0}
    (hw : w.comap (algebraMap g.Eb Ω) = g.vE) (hE : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AlgebraFamilyMonoidHypotheses g.vE) : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial g.Eb Ω w :=
  LogCoordinates.divisorOfMonomialIsMonomial_of_monomialEqUnitMulTerm hw (Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.satisfies_specLocalization g.vE hE) hE.alg.normFin
    (Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.monomialEqUnitMulTerm g.vE hE)

theorem divisorOfMonomialIsMonomial_of_isAmbientFieldOfGround {kk : Type u} [Field kk] (g : RankOneBase kk) (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] [Algebra g.Eb Ω] (hO : IsAmbientFieldOfGround g Ω)
    (hE : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AlgebraFamilyMonoidHypotheses g.vE) : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial g.Eb Ω (normValuation Ω) := by
  haveI := hO.algc
  exact divisorOfMonomialIsMonomial_of_comap_eq g (comap_normValuation_eq_valuation g Ω hO) hE

def EqualCharacteristicGroundProperty : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk) [CharP g.Eb p], Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → FormDescentProperties g

end Desingularization.SemistableReduction.LevelIdeals
