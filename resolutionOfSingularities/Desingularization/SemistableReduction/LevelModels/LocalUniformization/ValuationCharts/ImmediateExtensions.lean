import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.ResolutionAndLocalUniformization
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

noncomputable abbrev groundValuationRing (k : Type u) [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Subring k :=
  (w.comap (algebraMap k Ω)).integer

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def IsConjugateInvariantValuation (F : IntermediateField k Ω) : Prop :=
  ∀ a b : Ω, IsIntegral F a → aeval b (minpoly F a) = 0 → w b = w a

noncomputable def infDist (T : Ω) (E : IntermediateField k Ω) : ℝ≥0 := ⨅ c : E, w (T - c)

def SameRationalRankResidueTrdeg (l K : IntermediateField k Ω) : Prop :=
  rationalRank k (restrictValuation w l) = rationalRank k (restrictValuation w K) ∧ residueTrdeg k (restrictValuation w l) = residueTrdeg k (restrictValuation w K)

def HasPositiveCorank (K : IntermediateField k Ω) : Prop :=
  ((rationalRank k (restrictValuation w K) + residueTrdeg k (restrictValuation w K) : ℕ) : Cardinal.{u}) < Algebra.trdeg k K

def IsGaussVariable (K : IntermediateField k Ω) (a : Ω) : Prop :=
  a ≠ 0 ∧ ∀ G : Polynomial Ω, (∀ i, G.coeff i ∈ K) → ∀ i, w (G.coeff i) * w a ^ i ≤ w (G.eval a)

def IsImmediate (F L : IntermediateField k Ω) : Prop :=
  ∀ a ∈ L, a ≠ 0 → ∃ c ∈ F, w (a - c) < w a

end Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
