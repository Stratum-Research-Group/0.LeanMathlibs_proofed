import Desingularization.WeakFactorization.BirationalCobordism.ChartAlgebras
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.CobordismEnds
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism

universe u

variable (k : Type u) [Field k]

def ZeroWeightLiesOverIdealChart : Prop := ∀ {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)
  (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L),
  CobordismConditions k F Y I a₀ b₀ J0 Jinf D → BasicOpenChart k F Y I a₀ b₀ J0 Jinf D →
  ∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine F.embedding F.gradingElement Y) (gradedIdeal F.embedding F.gradingElement Y J0 Jinf), 0 ∈ weightSet F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) R →
    ∃ RY ∈ Y, LiesOver F.embedding R RY ∧ ∃ t ∈ I RY, t ≠ 0 ∧ F.gradingElement / F.embedding t ∈ R ∧ ∀ f ∈ I RY, F.embedding f / F.embedding t ∈ R

def WeightedPowerPrincipalOnBlowup : Prop := ∀ {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)
  (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L),
  CobordismConditions k F Y I a₀ b₀ J0 Jinf D → BlowupWeightsNonempty k F Y I a₀ b₀ J0 Jinf D → BasicOpenChart k F Y I a₀ b₀ J0 Jinf D →
  ∀ d e : ℕ, 2 * (a₀ + b₀ + 1).factorial ∣ d → 0 < d → (e : ℚ) = (1 / 2) * d →
  ∀ Q ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup Y I, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback Y (coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e)) Q

def IdealPrincipalOnLowerEnd : Prop := ∀ {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)
  (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L),
  CobordismConditions k F Y I a₀ b₀ J0 Jinf D → BlowupWeightsNonempty k F Y I a₀ b₀ J0 Jinf D → BasicOpenChart k F Y I a₀ b₀ J0 Jinf D →
  ∀ d e : ℕ, 0 < d → (e : ℚ) = (1 / 2) * d → ∀ charts : Set (Subalgebra k L),
  charts ⊆ chartFamily F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e →
  quotientAtWeight k F Y a₀ b₀ J0 Jinf (1 / 2) = ⋃ A ∈ charts, _root_.Desingularization.LogRegularModels.spec A →
  weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e = ⋃ A ∈ charts, _root_.Desingularization.LogRegularModels.spec (F.degreeZero A) →
  ∀ P ∈ weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback Y I) P

end Desingularization.WeakFactorization.CobordismEnds
