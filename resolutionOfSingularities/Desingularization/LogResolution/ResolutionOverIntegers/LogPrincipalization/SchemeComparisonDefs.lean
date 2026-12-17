import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable (k : Type u) [CommRing k]

def StalkRegularityIffImage : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : FunctionFieldModel S k K)
  (x : S), (IsRegularLocalRing (S.presheaf.stalk x) ↔ IsRegularLocalRing (M.point x)) ∧
    (IsIntegrallyClosed (S.presheaf.stalk x) ↔ IsIntegrallyClosed (M.point x))

def IsNormalVarietyOfIntegrallyClosed : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (S : Scheme.{u}) [IsIntegral S]
  (M : FunctionFieldModel S k K), (∀ x, IsIntegrallyClosed (M.point x)) → IsNormalVariety M.pointSpace

def IsCoherentIdealOfIdealSheaf : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (S : Scheme.{u}) [IsIntegral S]
  (M : FunctionFieldModel S k K) (I : S.IdealSheafData), I ≠ ⊥ → IsNormalVariety M.pointSpace → IsCoherentIdeal M.pointSpace (M.idealOfSheaf I)

def ExistsIdealSheafOfCoherentIdeal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (S : Scheme.{u}) [IsIntegral S]
  (M : FunctionFieldModel S k K) (J : IdealSheaf k K), IsNormalVariety M.pointSpace → IsCoherentIdeal M.pointSpace J →
    ∃ I : S.IdealSheafData, I ≠ ⊥ ∧ ∀ x, M.idealOfSheaf I (M.point x) = J (M.point x)

def IsCosupportedInOfSupportSubset : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : FunctionFieldModel S k K)
  (I : S.IdealSheafData) (Z : Closeds S), (I.support : Set S) ⊆ Z → IsCosupportedIn M.pointSpace (M.idealOfSheaf I) (M.closedSubsetIdeal Z)

def SupportSubsetOfIsCosupportedIn : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : FunctionFieldModel S k K)
  (I : S.IdealSheafData) (Z : Closeds S), IsCosupportedIn M.pointSpace (M.idealOfSheaf I) (pullback M.pointSpace (M.closedSubsetIdeal Z)) →
    (I.support : Set S) ⊆ Z
end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
