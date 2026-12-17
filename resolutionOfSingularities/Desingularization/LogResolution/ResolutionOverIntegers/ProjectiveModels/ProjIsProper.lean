import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ResolutionOverIntegersInputs
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceProper

attribute [local instance] MvPolynomial.gradedAlgebra

theorem algebraMap_homogeneousSubmodule_zero_surjective (R : Type u) [CommRing R] (N : ℕ) :
    Function.Surjective (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R 0)) := by
  rintro ⟨f, hf⟩
  have h0 : f.totalDegree = 0 := (MvPolynomial.totalDegree_zero_iff_isHomogeneous _).mpr hf
  exact ⟨f.coeff 0, Subtype.ext (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0).symm⟩

theorem isProper_projectiveSpace_toSpec (R : Type u) [CommRing R] (N : ℕ) : IsProper (Desingularization.LogResolution.ExistenceOfResolution.projectiveSpaceOfDim.toSpec R N) := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R
  have : IsScalarTower R (𝒜 0) (MvPolynomial (Fin (N + 1)) R) := .of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType (𝒜 0) (MvPolynomial (Fin (N + 1)) R) :=
    Algebra.FiniteType.of_restrictScalars_finiteType R _ _
  let g : Spec (CommRingCat.of (𝒜 0)) ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R (𝒜 0)))
  have : IsClosedImmersion g := IsClosedImmersion.spec_of_surjective _ (algebraMap_homogeneousSubmodule_zero_surjective R N)
  have : IsProper (Proj.toSpecZero 𝒜 ≫ g) := inferInstance
  exact this

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceProper

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution

open Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceProper

theorem projOverIsProper : ProjOverIsProper.{u} := by
  intro R _ X f ⟨N, j, hj, hjf⟩
  have := isProper_projectiveSpace_toSpec R N
  subst hjf
  infer_instance

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution
