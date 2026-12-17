import Mathlib
import Foliation.AllRanks.Global.Stages.ValuativeDominationStatements

universe u

namespace Foliation.AllRanks.Global.Stages

open Statement.RationalCharts Desingularization.LogRegularModels Compat.Torification Resolution

def BasicOpenContainsChartOverPoint : Prop :=
  ∀ {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
    (A : Subalgebra k K), A.FG → ∀ R ∈ spec A,
  ∀ (B : Subalgebra k E) (Q : Ideal B), Q.IsPrime → LiesOverPoint K B Q R →
    ∃ t ∈ B, t ∉ idealSet Q ∧ ∀ x ∈ A, ((x : K) : E) ∈ awayE B t

def ChartBasicOpenEqIntegralClosureBasicOpen : Prop :=
  ∀ {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
    (A : Subalgebra k K) (p : Ideal A), p.IsPrime →
  ∀ (B : Subalgebra k E), B.FG → (∀ x : K, (x : E) ∈ IntermediateField.adjoin k (B : Set E)) →
    (integralClosureIn K A (IntermediateField.adjoin k (B : Set E))).FG →
  ∀ (Q : Ideal B), Q.IsPrime →
  ∀ (M : Ideal (integralClosureIn K (Desingularization.LogRegularModels.localizationAt A p) (IntermediateField.adjoin k (B : Set E)))), M.IsMaximal →
    locE B Q = locE _ M →
    ∃ T ∈ B, T ∉ idealSet Q ∧ ∃ H ∈ integralClosureIn K A (IntermediateField.adjoin k (B : Set E)), H ≠ 0 ∧
      awayE B T = awayE (integralClosureIn K A (IntermediateField.adjoin k (B : Set E))) H

def IdealGluing : Prop :=
  ∀ {k E : Type u} [Field k] [Field E] [Algebra k E] (A : Subalgebra k E),
  ∀ {ι : Type} [Fintype ι] (h : ι → E), (∀ i, h i ∈ A) → (∀ i, h i ≠ 0) →
    (1 : E) ∈ spanIn A (Set.range h) →
  ∀ I : ι → Set E, (∀ i, ∃ I' : Ideal (awayE A (h i)), I i = idealSet I') →
    (∀ i j, spanIn (awayE A (h i * h j)) (I i) = spanIn (awayE A (h i * h j)) (I j)) →
    ∀ i, spanIn (awayE A (h i)) {x | x ∈ A ∧ ∀ i', x ∈ I i'} = I i

def ChartLeIntegralClosureBasicOpen : Prop :=
  ∀ {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
    (A : Subalgebra k K) (p : Ideal A), p.IsPrime →
  ∀ (B : Subalgebra k E), B.FG → (∀ x : K, (x : E) ∈ IntermediateField.adjoin k (B : Set E)) →
  ∀ (Q : Ideal B), Q.IsPrime →
  ∀ (M : Ideal (integralClosureIn K (Desingularization.LogRegularModels.localizationAt A p) (IntermediateField.adjoin k (B : Set E)))), M.IsMaximal →
    locE B Q = locE _ M →
    ∃ H ∈ integralClosureIn K A (IntermediateField.adjoin k (B : Set E)), H ≠ 0 ∧ H⁻¹ ∈ locE B Q ∧
      B ≤ awayE (integralClosureIn K A (IntermediateField.adjoin k (B : Set E))) H

end Foliation.AllRanks.Global.Stages
