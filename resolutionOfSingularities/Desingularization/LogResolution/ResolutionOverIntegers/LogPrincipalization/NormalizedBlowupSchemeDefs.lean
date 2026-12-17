import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SchemeComparisonDefs
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u
variable (k : Type u) [CommRing k]

def StalkRegularIffPointRegular : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (S : Scheme.{u}) [IsIntegral S]
  (M : FunctionFieldModel S k K) (x : S), (IsRegularLocalRing (S.presheaf.stalk x) ↔ IsRegularLocalRing (M.point x)) ∧
    (IsIntegrallyClosed (S.presheaf.stalk x) ↔ IsIntegrallyClosed (M.point x))

def NormalizedBlowupEqNormalizationBlowup : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (W : PointSpace k K) (J : IdealSheaf k K),
  (∀ R ∈ W, R ∈ spec R) → (∀ R ∈ W, ∃ T ⊆ (R : Set K), J R = spanIn R T) → normalizedBlowup W J = normalization (blowup W J)

def CompatibleComp : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (S S' S'' : Scheme.{u})
  [IsIntegral S] [IsIntegral S'] [IsIntegral S''] (M : FunctionFieldModel S k K) (M' : FunctionFieldModel S' k K) (M'' : FunctionFieldModel S'' k K)
  (f : S' ⟶ S) (g : S'' ⟶ S'), IsFunctionFieldCompatible M M' f → IsFunctionFieldCompatible M' M'' g → IsFunctionFieldCompatible M M'' (g ≫ f)

def PointIsLocal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (S : Scheme.{u}) [IsIntegral S]
  (M : FunctionFieldModel S k K) (x : S), M.point x ∈ spec (M.point x)

def DominatesUniquePoint : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (S : Scheme.{u}) [IsIntegral S]
  (M : FunctionFieldModel S k K) (O : Subalgebra k K) (x y : S), O ∈ spec O → Dominates O (M.point x) → Dominates O (M.point y) → x = y

def ValuationRingDominatesUniquePoint : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (S : Scheme.{u}) [IsIntegral S]
  (M : FunctionFieldModel S k K) (x y : S) (O : Subalgebra k K), (∀ z : K, z ∈ O ∨ z⁻¹ ∈ O) →
    Dominates O (M.point x) → Dominates O (M.point y) → x = y
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels
