import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SchemeComparisonDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.QuasiProjectiveModels
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable (Λ : Type u) [CommRing Λ]

def FiniteTypeSeparatedOfQuasiProjective : Prop := ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of Λ)), IsQuasiProjectiveOver f →
  LocallyOfFiniteType f ∧ QuasiCompact f ∧ IsSeparated f

def IsQuasiProjectivePointSpaceOfQuasiProjective : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
  (S : Scheme.{u}) [IsIntegral S] (M : FunctionFieldModel S Λ K), IsQuasiProjectiveOver M.s →
    (∀ x, IsIntegrallyClosed (M.point x)) → IsQuasiProjective M.pointSpace

def IsEffectiveCartierOfPrincipalPullback : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
  (S S' : Scheme.{u}) [IsIntegral S] [IsIntegral S'] (M : FunctionFieldModel S Λ K) (M' : FunctionFieldModel S' Λ K)
  (ν : S' ⟶ S) (I : S.IdealSheafData), I ≠ ⊥ → IsFunctionFieldCompatible M M' ν → (∀ w, Dominates (M'.point w) (M.point (ν.base w))) →
  (∀ w, IsPrincipalAt (pullback M.pointSpace (M.idealOfSheaf I)) (M'.point w)) → Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (I.comap ν)

variable (p : ℕ) [Fact p.Prime]

def ClosedSubsetIdealOfSubsetZeroLocusPrime : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
  (S : Scheme.{u}) [IsIntegral S] (M : FunctionFieldModel S Λ K) (Z : Closeds S), (Z : Set S) ⊆ natCastZeroLocus S p →
    Scheme.IdealSheafData.vanishingIdeal Z ≠ ⊥ ∧ (∀ x, (p : K) ∈ M.closedSubsetIdeal Z (M.point x)) ∧
    ∀ x, (1 : K) ∈ M.closedSubsetIdeal Z (M.point x) → x ∉ Z

end

end Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.QuasiProjectiveModels
