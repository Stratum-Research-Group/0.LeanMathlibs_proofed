import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PthRootSeries.LineCoeffBoundOfSolution
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

theorem overconvergentOfArc_of_charP {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    OverconvergentOfArc k p := by
  intro P _ _ _ hBig _ σ _ _ β i lam φ _ hbdd hD hinj hF u f ρ hρ hu hf0 hf hsol h1
  exact LineSeriesBound.exists_lineCoeff_bound_of_solution hBig β i lam φ hbdd hD hinj hF u f ρ hρ hu hf0 hf hsol h1

end Desingularization.SemistableReduction.ArtinSchreierDiscs
