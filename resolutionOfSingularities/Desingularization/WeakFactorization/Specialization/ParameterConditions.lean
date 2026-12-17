import Desingularization.WeakFactorization.Specialization.ParameterSetting
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModel
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory

namespace Desingularization.WeakFactorization.Specialization
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.SemistableReduction.SchemeModels

set_option synthInstance.maxHeartbeats 400000

universe u
variable (k : Type u) [Field k]

def ParameterIdealIsIdeal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (V : _root_.Desingularization.LogRegularModels.Model k K) (t : K) (A₀ : Subalgebra k K),
  ParameterSetting V t A₀ → _root_.Desingularization.LogRegularModels.IsCoherentIdeal V (parameterIdeal t)

def ParameterIdealPullback : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (Y : _root_.Desingularization.LogRegularModels.Model k K) (t : K) (R' : Subalgebra k K),
  (∀ R ∈ Y, t ∈ R) → (∃ R ∈ Y, _root_.Desingularization.LogRegularModels.Dominates R' R) → t ∈ R' → _root_.Desingularization.LogRegularModels.pullback Y (parameterIdeal t) R' = parameterIdeal t R'

def ParameterSettingDescends : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (Y : _root_.Desingularization.LogRegularModels.Model k K) (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (V : _root_.Desingularization.LogRegularModels.Model k K) (t : K)
  (A₀ : Subalgebra k K) (C : _root_.Desingularization.LogRegularModels.IdealSheaf k K), ParameterSetting Y t A₀ → IsModel Y π V → IsRegularSpace V → IsPermissibleCenter V (parameterIdeal t) C →
  ParameterSetting (_root_.Desingularization.LogRegularModels.normalizedBlowup V C) t A₀ → ParameterSetting V t A₀

def IsIsolatedFirstStratum {K : Type u} [Field K] [Algebra k K] (V : _root_.Desingularization.LogRegularModels.Model k K) (t : K) (A₀ ξ : Subalgebra k K) : Prop :=
  ξ ∈ V ∧ IsParameterStratum t ξ 1 ∧ ∀ R₀ ∈ V, ∀ j, IsParameterStratum t R₀ j →
    (∀ a ∈ A₀, (a ∈ _root_.Desingularization.LogRegularModels.nonUnits R₀ ↔ a ∈ _root_.Desingularization.LogRegularModels.nonUnits ξ)) → j = 1 ∧ R₀ = ξ

def ModelsCompatibleOn {X X' : Scheme.{u}} [IsIntegral X] [IsIntegral X'] {K : Type u} [Field K] [Algebra k K]
    (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel X k K) (M' : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel X' k K) (U : X.Opens) (U' : X'.Opens) (e : (U : Scheme.{u}) ≅ (U' : Scheme.{u})) :
    Prop :=
  ∀ (x : X) (h : x ∈ U), M.stalkSubalgebra x = M'.stalkSubalgebra (U'.ι.base (e.hom.base ⟨x, h⟩))

end Desingularization.WeakFactorization.Specialization
