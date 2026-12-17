import Desingularization.WeakFactorization.MonomialTowers.BlowupTowers
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers
open Desingularization.SemistableReduction.BallPresentations

universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def LocalMonomialGeneratorsDecomposition : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π F : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (Z : _root_.Desingularization.LogRegularModels.Model k K),
  SncSpace X π → Z ⊆ X →
  (∀ R ∈ Z, ∃ (A : Subalgebra k K) (S : Set K), Desingularization.LogRegularModels.IsAffineChart A ∧ Desingularization.LogRegularModels.spec A ⊆ X ∧ R ∈ Desingularization.LogRegularModels.spec A ∧ S.Finite ∧
    ∀ R' ∈ Desingularization.LogRegularModels.spec A, R' ∈ Z → S ⊆ _root_.Desingularization.LogRegularModels.monomials π R' ∧ F R' = _root_.Desingularization.LogRegularModels.spanIn R' S) →
  ∃ (N : ℕ) (m : Fin N → ℕ) (J : (α : Fin N) → Fin (m α) → _root_.Desingularization.LogRegularModels.IdealSheaf k K),
    (∀ α t, _root_.Desingularization.LogRegularModels.IsCoherentIdeal X (J α t) ∧ ∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (J α t) R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal π (J α t) R) ∧
    ∀ R ∈ Z, ∃ α, F R = sumIdeal (J α) R

def MonomialIdealDecomposition : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π F : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (Z : _root_.Desingularization.LogRegularModels.Model k K),
  SncSpace X π → Z ⊆ X → _root_.Desingularization.LogRegularModels.IsCoherentIdeal X F → (∀ R ∈ Z, _root_.Desingularization.LogRegularModels.IsMonomialIdeal π F R) →
  ∃ (N : ℕ) (m : Fin N → ℕ) (J : (α : Fin N) → Fin (m α) → _root_.Desingularization.LogRegularModels.IdealSheaf k K),
    (∀ α t, _root_.Desingularization.LogRegularModels.IsCoherentIdeal X (J α t) ∧ ∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (J α t) R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal π (J α t) R) ∧
    ∀ R ∈ Z, ∃ α, F R = sumIdeal (J α) R

end Desingularization.WeakFactorization.MonomialTowers
