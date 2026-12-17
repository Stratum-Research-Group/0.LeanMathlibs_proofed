import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.PolynomialFamilyDefs
import Desingularization.CompleteValuedFields.NonarchimedeanPBasisDefs

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields

variable (k : Type u) [Field k] (p : ℕ)

structure StateFrame {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0) {n : ℕ} (t : Fin n → K)
    (s : ℕ) : Prop where
  vff : Desingularization.IsRankOneFunctionFieldValuation k v
  thick : HasBoundedDerivations k v
  sep : IsSeparatingTranscendenceBasis k t
  gr : Desingularization.NonarchimedeanAnalysis.IsGradedPBasis v p t s
  le : s ≤ n

end Desingularization.SemistableReduction.AlgClosedValuedFields
