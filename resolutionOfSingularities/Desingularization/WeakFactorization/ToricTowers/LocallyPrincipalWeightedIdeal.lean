import Desingularization.WeakFactorization.ToricTowers.TowerHypotheses
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

section
variable (k : Type u) [Field k] [PerfectField k]

def WeightedIdealLocallyPrincipal : Prop := ∀ (K L : Type u) [Field K] [Algebra k K] [Field L] [Algebra k L] (S : WallSideData k K L)
  (T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (r : ℕ), TowerHypotheses S T r → ∀ R0 ∈ T.last, ∀ v : ℤ,
  ∃ A : Subalgebra k K, Desingularization.LogRegularModels.IsAffineChart A ∧ R0 ∈ Desingularization.LogRegularModels.spec A ∧ Desingularization.LogRegularModels.spec A ⊆ T.last ∧ ∃ β : K, β ≠ 0 ∧
    ∀ R ∈ Desingularization.LogRegularModels.spec A, weightedSections (S.weightIdeal (S.sign * S.bound)) S.bound S.sign v R = _root_.Desingularization.LogRegularModels.spanIn R {β}

end

end Desingularization.WeakFactorization.ToricTowers
