import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LocalUniformization.ResolutionAndUniformization

open AlgebraicGeometry CategoryTheory
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction

def HasMonomialChartUniformizationOfTrdegLE (k : Type u) [Field k] (n : ℕ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0), Desingularization.IsRankOneFunctionFieldValuation k v →
    Algebra.trdeg k K ≤ n → Desingularization.MonomialChartUniformization k v

def ForallFieldOfPrimeChar (S : ∀ (k : Type u) [Field k], ℕ → ℕ → Prop) : Prop :=
  ∀ (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (n : ℕ), S k p n

end Desingularization.SemistableReduction
