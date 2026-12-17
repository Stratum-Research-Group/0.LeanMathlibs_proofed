import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.RoundInputs
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def IsInducedPresentation {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R R'' : Subalgebra k K} (P : LogMonomialPresentation π II R) (P'' : LogMonomialPresentation π II R'') : Prop :=
  ∃ (σ : Fin P''.coordinates.r → Fin P.coordinates.r) (τ : Fin P''.coefficient' → Fin P.coefficient'),
    Function.Injective σ ∧ Function.Injective τ ∧
    (∀ i'', ((P''.coordinates.e i'' : Kˣ) : K) = ((P.coordinates.e (σ i'') : Kˣ) : K)) ∧
    (∀ i, _root_.Desingularization.LogRegularModels.IsUnitIn R'' ((P.coordinates.e i : Kˣ) : K) ↔ ∀ i'', σ i'' ≠ i) ∧
    (∀ j'', P''.coordinates.y (P''.unit j'') = P.coordinates.y (P.unit (τ j''))) ∧
    (∀ j, _root_.Desingularization.LogRegularModels.IsUnitIn R'' (P.coordinates.y (P.unit j)) ↔ ∀ j'', τ j'' ≠ j) ∧
    (∀ j'', P''.size j'' = (fun a => a ∘ σ) '' P.size (τ j'')) ∧
    P''.initialSize = (fun a => a ∘ σ) '' (P.initialSize ∪ ⋃ (j : Fin P.coefficient') (_ : _root_.Desingularization.LogRegularModels.IsUnitIn R'' (P.coordinates.y (P.unit j))), P.size j)

end

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def PresentationsExtendToChart : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K)
  (P : LogMonomialPresentation π II R), SncSpace X π → _root_.Desingularization.LogRegularModels.IsCoherentIdeal X II → R ∈ X →
  ∃ A : Subalgebra k K, Desingularization.LogRegularModels.IsAffineChart A ∧ R ∈ _root_.Desingularization.LogRegularModels.spec A ∧ _root_.Desingularization.LogRegularModels.spec A ⊆ X ∧
    ∀ R'' ∈ _root_.Desingularization.LogRegularModels.spec A, ∃ P'' : LogMonomialPresentation π II R'', IsInducedPresentation P P''

end Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
