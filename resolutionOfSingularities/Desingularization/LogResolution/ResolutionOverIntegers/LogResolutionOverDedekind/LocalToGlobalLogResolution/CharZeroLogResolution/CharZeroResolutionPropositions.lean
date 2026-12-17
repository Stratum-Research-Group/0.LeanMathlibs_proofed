import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ComponentLogResolutionDefs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.ProjectiveNormalizationProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.NagataRingProperties
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

def RegularCompletionMapOfQuasiExcellent : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A], CohenStructureAndGRings.IsQuasiExcellentCommRing A → CohenStructureAndGRings.IsRegularAlgebra A (CohenStructureAndGRings.LocalCompletion A)

def CompleteDomainFiniteOverNormal : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
    IsAdicComplete (maximalIdeal A) A → CharZero (ResidueField A) →
    ∀ (D : Type u) [CommRing D] [IsDomain D] [Algebra A D], Function.Surjective (algebraMap A D) →
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : IsNoetherianRing R) (_ : IsIntegrallyClosed R)
      (_ : Algebra R D), Function.Injective (algebraMap R D) ∧ Module.Finite R D ∧ CharZero R

def ExistsFiniteProjectiveNormalizationFamily : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
    IsAdicComplete (maximalIdeal A) A → CharZero (ResidueField A) →
    ∀ (Y : Scheme.{u}) (f : Y ⟶ Spec (CommRingCat.of A)), IsReduced Y → IsProjectiveOver f →
    ∃ (ι : Type u) (_ : Finite ι) (X : ι → Scheme.{u}) (ν : ∀ i, X i ⟶ Y),
      (∀ i, IsFinite (ν i)) ∧ CohenStructureAndGRings.IsNormalizationFamily ν ∧ ∀ i, IsProjectiveOver (ν i ≫ f)

def LocalLogResolutionWithDivisorsOfOneComponent : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
    IsAdicComplete (maximalIdeal A) A → CharZero (ResidueField A) → ComponentLogResolution.{u} A → LocalLogResolutionWithDivisors.{u} A

def OneComponentLogResolutionOfCharZero : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
    IsAdicComplete (maximalIdeal A) A → CharZero (ResidueField A) → ComponentLogResolution.{u} A

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
