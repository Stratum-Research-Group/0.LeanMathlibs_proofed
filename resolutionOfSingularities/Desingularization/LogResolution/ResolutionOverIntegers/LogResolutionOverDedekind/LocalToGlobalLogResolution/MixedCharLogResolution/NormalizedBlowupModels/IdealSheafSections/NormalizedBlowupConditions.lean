import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SchemeComparisonDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.SpecAxioms
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

def StalkRegularIffPoint (k : Type u) [CommRing k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S]
  (M : FunctionFieldModel S k K) (x : S), (IsRegularLocalRing (S.presheaf.stalk x) ↔ IsRegularLocalRing (M.point x)) ∧
    (IsIntegrallyClosed (S.presheaf.stalk x) ↔ IsIntegrallyClosed (M.point x))

def NormalizedBlowupEqNormalizationBlowup (k : Type u) [CommRing k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (W : PointSpace k K) (J : IdealSheaf k K),
  (∀ R ∈ W, R ∈ spec R) → (∀ R ∈ W, ∃ T ⊆ (R : Set K), J R = spanIn R T) → normalizedBlowup W J = Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.normalization (blowup W J)

def HasNormalizationModels (k : Type u) [CommRing k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S]
  (M : FunctionFieldModel S k K), ∃ (S' : Scheme.{u}) (_ : IsIntegral S') (M' : FunctionFieldModel S' k K) (f : S' ⟶ S),
    IsProper f ∧ IsFunctionFieldCompatible M M' f ∧ M'.pointSpace = Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.normalization M.pointSpace ∧ (∀ x', Dominates (M'.point x') (M.point (f.base x'))) ∧
    (∀ x', IsIntegrallyClosed (M'.point x')) ∧
    (∀ x', IsIntegrallyClosed (M.point (f.base x')) → M'.point x' = M.point (f.base x')) ∧
    ∀ V : S.Opens, (∀ x ∈ V, IsIntegrallyClosed (M.point x)) → IsIso (f ∣_ V)

def FunctionFieldCompatibleComp (k : Type u) [CommRing k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S S' S'' : Scheme.{u})
  [IsIntegral S] [IsIntegral S'] [IsIntegral S''] (M : FunctionFieldModel S k K) (M' : FunctionFieldModel S' k K) (M'' : FunctionFieldModel S'' k K)
  (f : S' ⟶ S) (g : S'' ⟶ S'), IsFunctionFieldCompatible M M' f → IsFunctionFieldCompatible M' M'' g → IsFunctionFieldCompatible M M'' (g ≫ f)

def PointIsLocal (k : Type u) [CommRing k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S]
  (M : FunctionFieldModel S k K) (x : S), M.point x ∈ spec (M.point x)

def DominatedPointUnique (k : Type u) [CommRing k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S]
  (M : FunctionFieldModel S k K) (O : Subalgebra k K) (x y : S), O ∈ spec O → Dominates O (M.point x) → Dominates O (M.point y) → x = y

def NotMemSupportOfOneMem (k : Type u) [CommRing k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S]
  (M : FunctionFieldModel S k K) (I : S.IdealSheafData) (x : S), (1 : K) ∈ M.idealOfSheaf I (M.point x) → x ∉ I.support

def ValuationDominatedPointUnique (k : Type u) [CommRing k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S]
  (M : FunctionFieldModel S k K) (x y : S) (O : Subalgebra k K), (∀ z : K, z ∈ O ∨ z⁻¹ ∈ O) →
    Dominates O (M.point x) → Dominates O (M.point y) → x = y
end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel
