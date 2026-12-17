import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.NormalizedBlowupOfCoherentIdeal
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelProperties
open AlgebraicGeometry CategoryTheory
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels
open Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u

structure SeparatedModel (S : Scheme.{u}) [IsIntegral S] (k K : Type u) [Field k] [Field K] [Algebra k K] extends Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField S k K where
  sep : IsSeparated (Limits.terminal.from S)
  kinG : ∀ c : k, ∃ a : Γ(S, ⊤), φ ((S.presheaf.germ ⊤ (genericPoint S) trivial).hom a) = algebraMap k K c

def Compatible {k K : Type u} [Field k] [Field K] [Algebra k K] {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S']
    (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K) (M' : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S' k K) (f : S' ⟶ S) : Prop := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsCompatibleWithFunctionFields M.toModelOfFunctionField M'.toModelOfFunctionField f

variable (k : Type u) [Field k]

def LocalRingMemSpec : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K)
  (x : S), M.stalkSubalgebra x ∈ Desingularization.LogRegularModels.spec (M.stalkSubalgebra x)

def DominatedPointUnique : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K)
  (O : Subalgebra k K) (x y : S), O ∈ Desingularization.LogRegularModels.spec O → Desingularization.LogRegularModels.Dominates O (M.stalkSubalgebra x) → Desingularization.LogRegularModels.Dominates O (M.stalkSubalgebra y) → x = y

def NotMemSupportOfOneMemIdeal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K)
  (I : S.IdealSheafData) (x : S), (1 : K) ∈ M.toIdealSheaf I (M.stalkSubalgebra x) → x ∉ I.support

def ValuationDominatedPointUnique : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K)
  (x y : S) (O : Subalgebra k K), (∀ z : K, z ∈ O ∨ z⁻¹ ∈ O) → Desingularization.LogRegularModels.Dominates O (M.stalkSubalgebra x) → Desingularization.LogRegularModels.Dominates O (M.stalkSubalgebra y) → x = y

end Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels
