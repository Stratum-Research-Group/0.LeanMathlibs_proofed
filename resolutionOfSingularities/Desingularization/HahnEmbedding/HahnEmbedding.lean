import Desingularization.HahnEmbedding.RealHahnSeries

open Set
open scoped NNReal

namespace Desingularization.AbsorbingWords
universe u

def ExistsHahnEmbedding : Prop :=
  ∀ (k : Type u) [Field k], ∃ (κ : Type u) (_ : Field κ) (_ : Algebra k κ), IsAlgClosed κ ∧
    ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ ∧
    ∀ (K : Type u) [Field K] [Algebra k K], Algebra.trdeg k K < Cardinal.aleph0 →
      ∀ v : Valuation K ℝ≥0, (∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) →
        ∃ P : K →ₐ[k] RealHahnSeries κ, ∀ f, ‖P f‖₊ = v f

end Desingularization.AbsorbingWords
