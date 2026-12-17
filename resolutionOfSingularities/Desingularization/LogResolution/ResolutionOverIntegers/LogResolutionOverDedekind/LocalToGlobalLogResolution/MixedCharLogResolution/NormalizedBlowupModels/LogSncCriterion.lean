import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.StrictTransformProperties
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

def IsLSncAtOfSncDOfIsPrincipalAt (k : Type u) [CommRing k] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : FunctionFieldModel S k K) (P : S.IdealSheafData) {N : ℕ}
    (e : Fin N → Subalgebra k K), Desingularization.LogResolution.ExistenceOfResolution.IsNormalScheme S → Function.Injective e →
    (∀ j, e j ∈ M.pointSpace ∧ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra (e j) ∧ (1 : K) ∈ M.idealOfSheaf P (e j)) →
    ∀ (m : ℕ) (D : Fin m → Set (Subalgebra k K)), (⋃ i, D i) = Set.range e →
    ∀ x : S, IsPrincipalAt (M.idealOfSheaf P) (M.point x) → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (M.idealOfSheaf P) D (M.point x) →
      IsLocallySncUnionAt S (P.support : Set S) (fun j => closureOfPoint M (e j)) x ∧
      ((1 : K) ∈ M.idealOfSheaf P (M.point x) → IsStrictNormalCrossingsFamilyAt S (fun j => closureOfPoint M (e j)) x)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties
