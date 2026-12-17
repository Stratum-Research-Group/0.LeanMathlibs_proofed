import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SchemeComparisonDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupSchemeDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.Realizability
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.NormalizedBlowupLogResolutionDefs
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

def IsCoherentIdealIdealOfSheaf (k : Type u) [CommRing k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S]
  (M : FunctionFieldModel S k K) (I : S.IdealSheafData), I ≠ ⊥ → IsNormalVariety M.pointSpace → IsCoherentIdeal M.pointSpace (M.idealOfSheaf I)

def ExistsIdealSheafOfCoherentIdeal (k : Type u) [CommRing k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S]
  (M : FunctionFieldModel S k K) (J : IdealSheaf k K), IsNormalVariety M.pointSpace → IsCoherentIdeal M.pointSpace J →
    ∃ I : S.IdealSheafData, I ≠ ⊥ ∧ ∀ x, M.idealOfSheaf I (M.point x) = J (M.point x)

def ExistsNormalizedBlowup (k : Type u) [CommRing k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K]
  (S : Scheme.{u}) [IsIntegral S] (M : FunctionFieldModel S k K) (J : S.IdealSheafData), J ≠ ⊥ →
  (∀ x, IsIntegrallyClosed (M.point x)) →
  ∃ (W : Scheme.{u}) (_ : IsIntegral W) (M' : FunctionFieldModel W k K) (ν : W ⟶ S),
    Desingularization.LogResolution.ExistenceOfResolution.IsNormalizedBlowup ν J ∧ IsFunctionFieldCompatible M M' ν ∧ M'.pointSpace = normalizedBlowup M.pointSpace (M.idealOfSheaf J) ∧
    ∀ w, Dominates (M'.point w) (M.point (ν.base w))

def ExistsNormalizationModel (k : Type u) [CommRing k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S]
  (M : FunctionFieldModel S k K), ∃ (S' : Scheme.{u}) (_ : IsIntegral S') (M' : FunctionFieldModel S' k K) (f : S' ⟶ S),
    IsProper f ∧ IsFunctionFieldCompatible M M' f ∧ M'.pointSpace = Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.normalization M.pointSpace ∧ (∀ x', Dominates (M'.point x') (M.point (f.base x'))) ∧
    (∀ x', IsIntegrallyClosed (M'.point x')) ∧
    (∀ x', IsIntegrallyClosed (M.point (f.base x')) → M'.point x' = M.point (f.base x')) ∧
    ∀ V : S.Opens, (∀ x ∈ V, IsIntegrallyClosed (M.point x)) → IsIso (f ∣_ V)

def IdealOfSheafComapEqPullback (k : Type u) [CommRing k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S S' : Scheme.{u})
  [IsIntegral S] [IsIntegral S'] (M : FunctionFieldModel S k K) (M' : FunctionFieldModel S' k K) (f : S' ⟶ S) (I : S.IdealSheafData),
  IsFunctionFieldCompatible M M' f → (∀ w, Dominates (M'.point w) (M.point (f.base w))) →
  ∀ w, M'.idealOfSheaf (I.comap f) (M'.point w) = pullback M.pointSpace (M.idealOfSheaf I) (M'.point w)

def IsOpenPreimageOfOpenSubspace (k : Type u) [CommRing k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S]
  (M : FunctionFieldModel S k K) (V : PointSpace k K), IsOpenSubspace V M.pointSpace → IsOpen {x : S | M.point x ∈ V}

def IsPrincipalAtIffStalkIdealIsPrincipal (k : Type u) [CommRing k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u})
  [IsIntegral S] (M : FunctionFieldModel S k K) (I : S.IdealSheafData) (x : S),
  IsPrincipalAt (M.idealOfSheaf I) (M.point x) ↔ (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.stalkIdeal I x).IsPrincipal

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties
