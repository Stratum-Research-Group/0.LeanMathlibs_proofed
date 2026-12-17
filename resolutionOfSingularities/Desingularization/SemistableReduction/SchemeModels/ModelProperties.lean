import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations
universe u

def IsCompatible {k K : Type u} [Field k] [Field K] [Algebra k K] {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S']
    (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K) (M' : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S' k K) (f : S' ⟶ S) : Prop :=
  ∀ (x' : S') (a : S.presheaf.stalk (f.base x')),
    M'.φ ((Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField x').hom ((f.stalkMap x').hom a)) = M.φ ((Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField (f.base x')).hom a)

variable (k : Type u) [Field k]

def ExistsBlowupModelIsoOffCenter : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K)
  (I : S.IdealSheafData), I ≠ ⊥ → ∃ (S' : Scheme.{u}) (_ : IsIntegral S') (M' : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S' k K) (f : S' ⟶ S),
    IsProper f ∧ Desingularization.SemistableReduction.SchemeModels.IsCompatible M M' f ∧ M'.spaceOfStalks = Desingularization.SemistableReduction.SchemeModels.blowup M.spaceOfStalks (M.idealOfIdealSheaf I) ∧ (∀ x', _root_.Desingularization.LogRegularModels.Dominates (M'.stalkSubalgebra x') (M.stalkSubalgebra (f.base x'))) ∧
    (∀ x', Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks (M.idealOfIdealSheaf I)) (M'.stalkSubalgebra x')) ∧
    (∀ x', (1 : K) ∈ M.idealOfIdealSheaf I (M.stalkSubalgebra (f.base x')) → M'.stalkSubalgebra x' = M.stalkSubalgebra (f.base x')) ∧
    ∀ V : S.Opens, (∀ x ∈ V, (1 : K) ∈ M.idealOfIdealSheaf I (M.stalkSubalgebra x)) → IsIso (f ∣_ V)

def ExistsNormalizationModelIsoOverNormalLocus : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K),
  ∃ (S' : Scheme.{u}) (_ : IsIntegral S') (M' : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S' k K) (f : S' ⟶ S),
    IsProper f ∧ Desingularization.SemistableReduction.SchemeModels.IsCompatible M M' f ∧ M'.spaceOfStalks = Desingularization.SemistableReduction.SchemeModels.normalization M.spaceOfStalks ∧ (∀ x', _root_.Desingularization.LogRegularModels.Dominates (M'.stalkSubalgebra x') (M.stalkSubalgebra (f.base x'))) ∧
    (∀ x', IsIntegrallyClosed (M'.stalkSubalgebra x')) ∧
    (∀ x', IsIntegrallyClosed (M.stalkSubalgebra (f.base x')) → M'.stalkSubalgebra x' = M.stalkSubalgebra (f.base x')) ∧
    ∀ V : S.Opens, (∀ x ∈ V, IsIntegrallyClosed (M.stalkSubalgebra x)) → IsIso (f ∣_ V)

def ExistsIdealSheafOfPullback : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S S' : Scheme.{u}) [IsIntegral S] [IsIntegral S']
  (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K) (M' : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S' k K) (f : S' ⟶ S) (I : S.IdealSheafData), I ≠ ⊥ → Desingularization.SemistableReduction.SchemeModels.IsCompatible M M' f →
  ∃ I' : S'.IdealSheafData, I' ≠ ⊥ ∧ ∀ x', M'.idealOfIdealSheaf I' (M'.stalkSubalgebra x') = _root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks (M.idealOfIdealSheaf I) (M'.stalkSubalgebra x')

def CompatibilityClosedUnderComp : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S S' S'' : Scheme.{u}) [IsIntegral S] [IsIntegral S']
  [IsIntegral S''] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K) (M' : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S' k K) (M'' : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S'' k K) (f : S' ⟶ S) (g : S'' ⟶ S'),
  Desingularization.SemistableReduction.SchemeModels.IsCompatible M M' f → Desingularization.SemistableReduction.SchemeModels.IsCompatible M' M'' g → Desingularization.SemistableReduction.SchemeModels.IsCompatible M M'' (g ≫ f)
end Desingularization.SemistableReduction.SchemeModels
