import Foliation.Compat.Regularity.BirationalModelProperties
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Foliation.Compat.Regularity
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Torification
universe u

def IsCompatibleModelMap {k K : Type u} [Field k] [Field K] [Algebra k K] {S S' : Scheme.{u}} [AlgebraicGeometry.IsIntegral S] [AlgebraicGeometry.IsIntegral S']
    (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K) (M' : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S' k K) (f : S' ⟶ S) : Prop :=
  ∀ (x' : S') (a : S.presheaf.stalk (f.base x')),
    M'.φ ((Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField x').hom ((f.stalkMap x').hom a)) = M.φ ((Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField (f.base x')).hom a)

variable (k : Type u) [Field k]

def ExistsBlowupModel : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [AlgebraicGeometry.IsIntegral S] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K)
  (I : S.IdealSheafData), I ≠ ⊥ → ∃ (S' : Scheme.{u}) (_ : AlgebraicGeometry.IsIntegral S') (M' : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S' k K) (f : S' ⟶ S),
    IsProper f ∧ IsCompatibleModelMap M M' f ∧ M'.spaceOfStalks = Desingularization.SemistableReduction.SchemeModels.blowup M.spaceOfStalks (M.idealOfIdealSheaf I) ∧ (∀ x', Dominates (M'.stalkSubalgebra x') (M.stalkSubalgebra (f.base x'))) ∧
    (∀ x', IsPrincipalAt (pullback M.spaceOfStalks (M.idealOfIdealSheaf I)) (M'.stalkSubalgebra x')) ∧
    (∀ x', (1 : K) ∈ M.idealOfIdealSheaf I (M.stalkSubalgebra (f.base x')) → M'.stalkSubalgebra x' = M.stalkSubalgebra (f.base x')) ∧
    ∀ V : S.Opens, (∀ x ∈ V, (1 : K) ∈ M.idealOfIdealSheaf I (M.stalkSubalgebra x)) → IsIso (f ∣_ V)

def ExistsNormalizationModel : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [AlgebraicGeometry.IsIntegral S] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K),
  ∃ (S' : Scheme.{u}) (_ : AlgebraicGeometry.IsIntegral S') (M' : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S' k K) (f : S' ⟶ S),
    IsProper f ∧ IsCompatibleModelMap M M' f ∧ M'.spaceOfStalks = Desingularization.SemistableReduction.SchemeModels.normalization M.spaceOfStalks ∧ (∀ x', Dominates (M'.stalkSubalgebra x') (M.stalkSubalgebra (f.base x'))) ∧
    (∀ x', IsIntegrallyClosed (M'.stalkSubalgebra x')) ∧
    (∀ x', IsIntegrallyClosed (M.stalkSubalgebra (f.base x')) → M'.stalkSubalgebra x' = M.stalkSubalgebra (f.base x')) ∧
    ∀ V : S.Opens, (∀ x ∈ V, IsIntegrallyClosed (M.stalkSubalgebra x)) → IsIso (f ∣_ V)

def ExistsPullbackIdealSheaf : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S S' : Scheme.{u}) [AlgebraicGeometry.IsIntegral S] [AlgebraicGeometry.IsIntegral S']
  (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K) (M' : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S' k K) (f : S' ⟶ S) (I : S.IdealSheafData), I ≠ ⊥ → IsCompatibleModelMap M M' f →
  ∃ I' : S'.IdealSheafData, I' ≠ ⊥ ∧ ∀ x', M'.idealOfIdealSheaf I' (M'.stalkSubalgebra x') = pullback M.spaceOfStalks (M.idealOfIdealSheaf I) (M'.stalkSubalgebra x')

def CompatibleModelMapComp : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S S' S'' : Scheme.{u}) [AlgebraicGeometry.IsIntegral S] [AlgebraicGeometry.IsIntegral S']
  [AlgebraicGeometry.IsIntegral S''] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K) (M' : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S' k K) (M'' : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S'' k K) (f : S' ⟶ S) (g : S'' ⟶ S'),
  IsCompatibleModelMap M M' f → IsCompatibleModelMap M' M'' g → IsCompatibleModelMap M M'' (g ≫ f)
end Foliation.Compat.Regularity
