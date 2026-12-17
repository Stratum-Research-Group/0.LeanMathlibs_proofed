import Desingularization.WeakFactorization.BirationalCobordism.ChartAlgebras
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.QuotientsAsBlowups
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism

universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

def QuotientMemSpec (F : GradedExtension k K L) : Prop := ∀ (A R : Subalgebra k L), F.grading.IsInvariant A →
  (∃ w ∈ A, w ≠ 0 ∧ w⁻¹ ∈ A ∧ ∃ m : ℤ, m ≠ 0 ∧ w ∈ F.homogeneousPart m) → R ∈ _root_.Desingularization.LogRegularModels.spec A → F.degreeZero R ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A)

def ExistsDominatingLocalRing (F : GradedExtension k K L) : Prop := ∀ (C : Subalgebra k L) (R'' : Subalgebra k K), F.grading.IsInvariant C → Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R'' →
  (∀ x ∈ R'', F.embedding x ∈ C) → (∀ c ∈ C, c ∈ F.homogeneousPart 0 → ∃ x ∈ R'', F.embedding x = c) →
  ∃ S : Subalgebra k L, Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra S ∧ C ≤ S ∧ _root_.Desingularization.LogRegularModels.Dominates (F.degreeZero S) R''

def IntegralOverWeightedGenerators (F : GradedExtension k K L) : Prop := ∀ (G : Set L) (T0 : Subalgebra k K) (u : L) (s : ℤ) (Nw : ℕ),
  (s = 1 ∨ s = -1) → 0 < Nw → u ≠ 0 → u ∈ F.homogeneousPart (s * Nw) →
  (∀ y ∈ G, ∃ δ : ℤ, y ∈ F.homogeneousPart δ ∧ (δ ≠ 0 → δ.natAbs ∣ Nw) ∧
    (δ = 0 → ∃ x ∈ T0, F.embedding x = y) ∧
    (0 < s * δ → ∃ x ∈ T0, F.embedding x = y ^ (Nw / δ.natAbs) * u⁻¹) ∧
    (s * δ < 0 → ∃ x ∈ T0, F.embedding x = y ^ (Nw / δ.natAbs) * u)) →
  ∀ (t : ℤ) (a : L), a ∈ Algebra.adjoin k G → a ∈ F.homogeneousPart (t * (s * Nw)) →
    ∃ x : K, IsIntegral T0 x ∧ F.embedding x = a * u ^ (-t)

def DegreeSpanSelection (F : GradedExtension k K L) : Prop := ∀ (A : Subalgebra k L) (R : Subalgebra k K), F.grading.IsInvariant A → ∀ (D : ℤ) (c : L),
  c ∈ Algebra.adjoin k ((F.embedding '' (R : Set K)) ∪ (A : Set L)) → c ∈ F.homogeneousPart D →
  c ∈ Submodule.span k {x | ∃ r ∈ R, ∃ a ∈ A, a ∈ F.homogeneousPart D ∧ x = F.embedding r * a}

def AdjoinFractionForm (F : GradedExtension k K L) : Prop := ∀ (A : Subalgebra k L) (R0 : Subalgebra k K), R0 ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A) →
  ∀ c ∈ Algebra.adjoin k ((F.embedding '' (R0 : Set K)) ∪ (A : Set L)), ∃ a ∈ A, ∃ b ∈ F.degreeZero A, _root_.Desingularization.LogRegularModels.IsUnitIn R0 b ∧ c = a / F.embedding b

def HomogeneousUnitGenerator (F : GradedExtension k K L) : Prop := ∀ (G : Set L) (R : Subalgebra k L) (s : ℤ), Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R →
  (∀ y ∈ G, ∃ δ : ℤ, y ∈ F.homogeneousPart δ) → Algebra.adjoin k G ≤ R → ∀ (f : L) (m : ℤ), f ∈ Algebra.adjoin k G →
  _root_.Desingularization.LogRegularModels.IsUnitIn R f → f ∈ F.homogeneousPart m → 0 < s * m → ∃ y ∈ G, ∃ δ : ℤ, y ∈ F.homogeneousPart δ ∧ 0 < s * δ ∧ _root_.Desingularization.LogRegularModels.IsUnitIn R y

def QuotientInBlowupChart (F : GradedExtension k K L) : Prop := ∀ (charts : Set (Subalgebra k L)) (A : Subalgebra k L) (G : Set L)
  (R : Subalgebra k L) (R0 : Subalgebra k K) (j : K) (s : ℤ) (Nw : ℕ), (s = 1 ∨ s = -1) → 0 < Nw → A ∈ charts →
  Desingularization.LogRegularModels.IsAffineChart A → F.grading.IsInvariant A → A = Algebra.adjoin k G →
  (∀ y ∈ G, ∃ δ : ℤ, y ∈ F.homogeneousPart δ ∧ (δ ≠ 0 → δ.natAbs ∣ Nw)) → R ∈ _root_.Desingularization.LogRegularModels.spec A → R0 ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A) → R0 ≤ F.degreeZero R →
  j ≠ 0 → F.embedding j * F.gradingElement ^ (s * Nw) ∈ Algebra.adjoin k ((F.embedding '' (R0 : Set K)) ∪ (A : Set L)) →
  _root_.Desingularization.LogRegularModels.IsUnitIn R (F.embedding j * F.gradingElement ^ (s * Nw)) → (∀ g ∈ weightIdeal F charts (s * Nw) R0, F.embedding g * F.gradingElement ^ (s * Nw) ∈ R) →
  F.degreeZero R ∈ _root_.Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((R0 : Set K) ∪ (fun f => f / j) '' weightIdeal F charts (s * Nw) R0)))

end Desingularization.WeakFactorization.QuotientsAsBlowups
