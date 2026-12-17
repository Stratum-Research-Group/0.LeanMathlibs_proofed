import Desingularization.SemistableReduction.ValuedFields.SemistableModel.ResolutionProblems
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.LocalUniformization

noncomputable abbrev valuationRing (k : Type u) [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Subring k :=
  (w.comap (algebraMap k Ω)).integer

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def HasIsomorphicValueGroup (F : IntermediateField k Ω) : Prop :=
  ∀ a b : Ω, IsIntegral F a → aeval b (minpoly F a) = 0 → w b = w a

noncomputable def dist (T : Ω) (E : IntermediateField k Ω) : ℝ≥0 := ⨅ c : E, w (T - c)

def HasSameRationalRankAndResidueTranscendenceDegree (l K : IntermediateField k Ω) : Prop :=
  rationalRank k (restrict w l) = rationalRank k (restrict w K) ∧ residueTranscendenceDegree k (restrict w l) = residueTranscendenceDegree k (restrict w K)

def HasPositiveCorank (K : IntermediateField k Ω) : Prop :=
  ((rationalRank k (restrict w K) + residueTranscendenceDegree k (restrict w K) : ℕ) : Cardinal.{u}) < Algebra.trdeg k K

def IsImmediate (F L : IntermediateField k Ω) : Prop :=
  ∀ a ∈ L, a ≠ 0 → ∃ c ∈ F, w (a - c) < w a

noncomputable def potential (l : IntermediateField k Ω) (U : Ω) (ψ : Polynomial Ω) : ℕ := by
  classical exact Multiset.card (ψ.roots.filter fun τ => ∀ c ∈ l, w (U - τ) < w (U - c))

end Desingularization.SemistableReduction.RegularModels.LocalUniformization
