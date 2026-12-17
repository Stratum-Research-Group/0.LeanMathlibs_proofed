import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.FunctionFieldModelProperties
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u

def IsCompatible {k K : Type u} [Field k] [Field K] [Algebra k K] {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S']
    (M : FunctionFieldModel S k K) (M' : FunctionFieldModel S' k K) (f : S' ⟶ S) : Prop :=
  ∀ (x' : S') (a : S.presheaf.stalk (f.base x')),
    M'.φ ((stalkToFunctionField x').hom ((f.stalkMap x').hom a)) = M.φ ((stalkToFunctionField (f.base x')).hom a)

variable (k : Type u) [Field k]

def ExistsBlowupModel : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : FunctionFieldModel S k K)
  (I : S.IdealSheafData), I ≠ ⊥ → ∃ (S' : Scheme.{u}) (_ : IsIntegral S') (M' : FunctionFieldModel S' k K) (f : S' ⟶ S),
    IsProper f ∧ IsCompatible M M' f ∧ M'.space = blowup M.space (M.idealOfSheaf I) ∧ (∀ x', Dominates (M'.stalkSubalgebra x') (M.stalkSubalgebra (f.base x'))) ∧
    (∀ x', IsPrincipalAt (pullback M.space (M.idealOfSheaf I)) (M'.stalkSubalgebra x')) ∧
    (∀ x', (1 : K) ∈ M.idealOfSheaf I (M.stalkSubalgebra (f.base x')) → M'.stalkSubalgebra x' = M.stalkSubalgebra (f.base x')) ∧
    ∀ V : S.Opens, (∀ x ∈ V, (1 : K) ∈ M.idealOfSheaf I (M.stalkSubalgebra x)) → IsIso (f ∣_ V)

def ExistsNormalizationModel : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : FunctionFieldModel S k K),
  ∃ (S' : Scheme.{u}) (_ : IsIntegral S') (M' : FunctionFieldModel S' k K) (f : S' ⟶ S),
    IsProper f ∧ IsCompatible M M' f ∧ M'.space = normalization M.space ∧ (∀ x', Dominates (M'.stalkSubalgebra x') (M.stalkSubalgebra (f.base x'))) ∧
    (∀ x', IsIntegrallyClosed (M'.stalkSubalgebra x')) ∧
    (∀ x', IsIntegrallyClosed (M.stalkSubalgebra (f.base x')) → M'.stalkSubalgebra x' = M.stalkSubalgebra (f.base x')) ∧
    ∀ V : S.Opens, (∀ x ∈ V, IsIntegrallyClosed (M.stalkSubalgebra x)) → IsIso (f ∣_ V)

def ExistsPullbackIdealSheaf : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S S' : Scheme.{u}) [IsIntegral S] [IsIntegral S']
  (M : FunctionFieldModel S k K) (M' : FunctionFieldModel S' k K) (f : S' ⟶ S) (I : S.IdealSheafData), I ≠ ⊥ → IsCompatible M M' f →
  ∃ I' : S'.IdealSheafData, I' ≠ ⊥ ∧ ∀ x', M'.idealOfSheaf I' (M'.stalkSubalgebra x') = pullback M.space (M.idealOfSheaf I) (M'.stalkSubalgebra x')

def IsCompatibleComp : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S S' S'' : Scheme.{u}) [IsIntegral S] [IsIntegral S']
  [IsIntegral S''] (M : FunctionFieldModel S k K) (M' : FunctionFieldModel S' k K) (M'' : FunctionFieldModel S'' k K) (f : S' ⟶ S) (g : S'' ⟶ S'),
  IsCompatible M M' f → IsCompatible M' M'' g → IsCompatible M M'' (g ≫ f)
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
