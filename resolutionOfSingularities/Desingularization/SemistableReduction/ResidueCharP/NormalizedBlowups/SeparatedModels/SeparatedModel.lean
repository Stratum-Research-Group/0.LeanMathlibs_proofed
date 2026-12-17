import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.GenericFiberExtension
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelProperties
open AlgebraicGeometry CategoryTheory
open scoped NNReal
namespace Desingularization.SemistableReduction.BlowupModels
open Desingularization.SemistableReduction.SchemeModels Desingularization.RegularLocalRings Desingularization.SemistableReduction.LevelIdeals Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u

structure SeparatedModel (S : Scheme.{u}) [IsIntegral S] {k : Type u} [Field k] (vk : Valuation k ℝ≥0) (K : Type u) [Field K] [Algebra k K] extends ValuedFunctionFieldModel S vk K where
  sep : IsSeparated (Limits.terminal.from S)
  kinG : ∀ c : vk.integer, ∃ a : Γ(S, ⊤), φ ((S.presheaf.germ ⊤ (genericPoint S) trivial).hom a) = algebraMap k K (c : k)

def IsCompatible {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K] {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S']
    (M : SeparatedModel S vk K) (M' : SeparatedModel S' vk K) (f : S' ⟶ S) : Prop := IsCompatibleModels M.toValuedFunctionFieldModel M'.toValuedFunctionFieldModel f

variable {k : Type u} [Field k] (vk : Valuation k ℝ≥0)

def LocalRingMemSpecSelf : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : SeparatedModel S vk K)
  (x : S), M.stalkSubalgebra x ∈ spec (M.stalkSubalgebra x)

def DominatingPointUnique : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : SeparatedModel S vk K)
  (O : Subalgebra vk.integer K) (x y : S), O ∈ spec O → Dominates O (M.stalkSubalgebra x) → Dominates O (M.stalkSubalgebra y) → x = y

def NotMemSupportOfOneMemIdeal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : SeparatedModel S vk K)
  (I : S.IdealSheafData) (x : S), (1 : K) ∈ M.idealOfIdealSheaf I (M.stalkSubalgebra x) → x ∉ I.support

def EqOfDominatedByValuationRing : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : SeparatedModel S vk K)
  (x y : S) (O : Subalgebra vk.integer K), (∀ z : K, z ∈ O ∨ z⁻¹ ∈ O) → Dominates O (M.stalkSubalgebra x) → Dominates O (M.stalkSubalgebra y) → x = y

end Desingularization.SemistableReduction.BlowupModels
