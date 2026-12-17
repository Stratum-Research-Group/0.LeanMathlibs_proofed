import Desingularization.SemistableReduction.SchemeModels.ModelProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations
universe u
variable (k : Type u) [Field k]

def StalkSubalgebraMemSpecSelf : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K)
  (x : S), M.stalkSubalgebra x ∈ _root_.Desingularization.LogRegularModels.spec (M.stalkSubalgebra x)

def DominationDeterminesPoint : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K)
  (O : Subalgebra k K) (x y : S), O ∈ _root_.Desingularization.LogRegularModels.spec O → _root_.Desingularization.LogRegularModels.Dominates O (M.stalkSubalgebra x) → _root_.Desingularization.LogRegularModels.Dominates O (M.stalkSubalgebra y) → x = y

def NotMemSupportOfOneMemIdeal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K)
  (I : S.IdealSheafData) (x : S), (1 : K) ∈ M.idealOfIdealSheaf I (M.stalkSubalgebra x) → x ∉ I.support
end Desingularization.SemistableReduction.SchemeModels
