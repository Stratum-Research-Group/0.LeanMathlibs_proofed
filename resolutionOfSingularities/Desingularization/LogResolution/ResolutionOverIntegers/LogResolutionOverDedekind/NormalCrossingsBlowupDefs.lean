import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.NormalizedBlowupLogResolutionDefs
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionAtPrimes
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompleteLocalResolutionReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CohenRingEmbeddedResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.QuasiExcellentResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalResolutionReduction
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

def fiberOver {X : Scheme.{u}} {R : Type u} [CommRing R] (f : X ⟶ Spec (CommRingCat.of R)) (M : Ideal R) : Set X :=
  {x | PrimeSpectrum.asIdeal (f.base x) = M}

def preimageCloseds {W X : Scheme.{u}} (ν : W ⟶ X) (Z : TopologicalSpace.Closeds X) : TopologicalSpace.Closeds W :=
  ⟨ν.base ⁻¹' (Z : Set X), Z.2.preimage ν.base.hom.continuous⟩

def NormalCrossingsFamilyAtOfNormalCrossingsAt : Prop :=
  ∀ (X : Scheme.{u}) [IsLocallyNoetherian X] (B : TopologicalSpace.Closeds X) {q : ℕ}
    (L : Fin q → TopologicalSpace.Closeds X), (∀ i, IsIrreducible (L i : Set X)) →
    (∀ i j, (L i : Set X) ⊆ L j → i = j) → (∀ i, (L i : Set X) ⊆ B) →
    ∀ x : X, AdmissibleModification.IsStrictNormalCrossingsDivisorAt (Scheme.IdealSheafData.vanishingIdeal B) x →
      (∀ C : Set X, Maximal (fun C' : Set X => IsIrreducible C' ∧ C' ⊆ (B : Set X)) C → x ∈ C →
        ∃ i, (L i : Set X) = C) → IsStrictNormalCrossingsFamilyAt X L x

def NormalCrossingsAtOfFamilyAt : Prop :=
  ∀ (X : Scheme.{u}) [IsLocallyNoetherian X] (B : TopologicalSpace.Closeds X) {q : ℕ}
    (L : Fin q → TopologicalSpace.Closeds X) (x : X), IsStrictNormalCrossingsFamilyAt X L x →
    (∃ U : X.Opens, x ∈ U ∧ (B : Set X) ∩ U = (⋃ i, (L i : Set X)) ∩ U) →
    AdmissibleModification.IsStrictNormalCrossingsDivisorAt (Scheme.IdealSheafData.vanishingIdeal B) x

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution
