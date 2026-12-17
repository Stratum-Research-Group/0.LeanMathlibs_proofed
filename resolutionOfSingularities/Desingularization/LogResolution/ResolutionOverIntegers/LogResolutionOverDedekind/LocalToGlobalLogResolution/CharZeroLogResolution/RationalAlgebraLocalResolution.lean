import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.CharZeroResolutionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompletionNoetherianComplete
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

namespace CharZeroResidueField

theorem charZero_residueField_of_ringHom (A B : Type u) [CommRing A] [Algebra ℚ A] [CommRing B] [IsLocalRing B]
    (φ : A →+* B) : CharZero (ResidueField B) :=
  charZero_of_injective_ringHom (((residue B).comp φ).comp (algebraMap ℚ A)).injective

end CharZeroResidueField

theorem localLogResolutionOfRationalAlgebra_of_oneComponent (h1 : LocalLogResolutionOfRegularCompletion.{u}) (hQ : RegularCompletionMapOfQuasiExcellent.{u}) (hCD : LocalLogResolutionWithDivisorsOfOneComponent.{u}) (hC : OneComponentLogResolutionOfCharZero.{u}) : LocalLogResolutionOfRationalAlgebra.{u} := by
  intro A _ _ _ hqe
  have : IsNoetherianRing A := hqe.1
  obtain ⟨hN, hcompl, -⟩ := CohenStructureAndGRings.completionIsNoetherianComplete.{u} A
  have : IsNoetherianRing (CohenStructureAndGRings.LocalCompletion A) := hN
  have h0 : CharZero (ResidueField (CohenStructureAndGRings.LocalCompletion A)) :=
    CharZeroResidueField.charZero_residueField_of_ringHom A (CohenStructureAndGRings.LocalCompletion A) (algebraMap A (CohenStructureAndGRings.LocalCompletion A))
  exact h1 A (hQ A hqe) (hCD (CohenStructureAndGRings.LocalCompletion A) hcompl h0 (hC (CohenStructureAndGRings.LocalCompletion A) hcompl h0))

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
