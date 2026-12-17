import Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.CenterConditions
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers Desingularization.WeakFactorization.MonomialTowers.InvariantRounds

universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def GenericPointOverCenterUnique : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π II C : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ρ₀ : ℕ),
  ResidualPrincipalInput X π II ρ₀ → GoodCenter X π II ρ₀ C → ∀ z ∈ X, z ∈ nonMonomialLocusGenericPoints X π II ρ₀ → (1 : K) ∉ C z →
  ∀ z₁ ∈ nonMonomialLocusGenericPoints (_root_.Desingularization.LogRegularModels.normalizedBlowup X C) (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) ρ₀, ∀ z₂ ∈ nonMonomialLocusGenericPoints (_root_.Desingularization.LogRegularModels.normalizedBlowup X C) (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) ρ₀,
    _root_.Desingularization.LogRegularModels.Dominates z₁ z → _root_.Desingularization.LogRegularModels.Dominates z₂ z → z₁ = z₂

end Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup
