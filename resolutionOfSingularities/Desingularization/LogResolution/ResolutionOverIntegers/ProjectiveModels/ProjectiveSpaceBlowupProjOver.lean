import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ResolutionOverIntegersInputs
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveBlowup

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable abbrev chart (R : Type u) [CommRing R] (N : ℕ) (i : Fin (N + 1)) :
    Spec (CommRingCat.of (HomogeneousLocalization.Away
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i))) ⟶ projectiveSpaceOfDim R N :=
  Proj.awayι _ (MvPolynomial.X i) ((MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_X R i)) Nat.one_pos

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveBlowup
