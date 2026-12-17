import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SchemeComparisonDefs
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ProjIsProper
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace ProjectiveCoordinates
attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R] (N : ℕ)

theorem X_mem_degree_one (i : Fin (N + 1)) : (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) R) ∈
    MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R 1 :=
  MvPolynomial.isHomogeneous_X R i

theorem X_mem_degree_one_nsmul_one (i : Fin (N + 1)) : (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) R) ∈
    MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R (1 • 1) :=
  X_mem_degree_one R N i

instance instIsScalarTowerHomogeneousSubmoduleZeroMvPolynomial :
    IsScalarTower R (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R 0)
      (MvPolynomial (Fin (N + 1)) R) := .of_algebraMap_eq fun _ => rfl

theorem adjoin_range_X_eq_top : Algebra.adjoin (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R 0)
    (Set.range (MvPolynomial.X : Fin (N + 1) → MvPolynomial (Fin (N + 1)) R)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Algebra.adjoin R
      (Set.range (MvPolynomial.X : Fin (N + 1) → MvPolynomial (Fin (N + 1)) R)) := by
    rw [MvPolynomial.adjoin_range_X]; trivial
  have hle : Algebra.adjoin R
      (Set.range (MvPolynomial.X : Fin (N + 1) → MvPolynomial (Fin (N + 1)) R)) ≤
      (Algebra.adjoin (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R 0)
        (Set.range MvPolynomial.X)).restrictScalars R :=
    Algebra.adjoin_le (Algebra.subset_adjoin (R := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R 0))
  exact hle hx

theorem iSup_basicOpen_X_eq_top : ⨆ i, Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
    (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) R) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) _
    (fun i => ⟨1, X_mem_degree_one R N i⟩) (adjoin_range_X_eq_top R N)

noncomputable def coordinateRatio (a i : Fin (N + 1)) : Away (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
    (MvPolynomial.X a : MvPolynomial (Fin (N + 1)) R) :=
  Away.mk (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (X_mem_degree_one R N a) 1 (MvPolynomial.X i)
    (X_mem_degree_one_nsmul_one R N i)

theorem away_mk_prod_X_pow_eq_prod_coordinateRatio_pow (a : Fin (N + 1)) (n : ℕ) (ai : Fin (N + 1) → ℕ) (hn : ∑ i, ai i = n) (h) :
    Away.mk (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (X_mem_degree_one R N a) n
      (∏ i, MvPolynomial.X i ^ ai i) h = ∏ i, coordinateRatio R N a i ^ ai i := by
  apply (show Function.Injective (algebraMap (Away (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
    (MvPolynomial.X a : MvPolynomial (Fin (N + 1)) R))
    (Localization.Away (MvPolynomial.X a : MvPolynomial (Fin (N + 1)) R))) from val_injective _)
  simp only [map_pow, map_prod, HomogeneousLocalization.algebraMap_apply, coordinateRatio, Away.val_mk,
    Localization.mk_pow, Localization.mk_prod]
  congr 1
  apply Subtype.ext
  simp only [SubmonoidClass.coe_pow, pow_one,
    Finset.prod_pow_eq_pow_sum, hn]

end ProjectiveCoordinates
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
