import Desingularization.LogResolution.FunctionFieldModels.FunctionFieldModelProperties
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.SchemeModels
namespace ProjectiveModel
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (k : Type u) [Field k] (N : ℕ)

lemma algebraMap_degreeZero_comp_algebraMap :
    (algebraMap (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k 0)
      (MvPolynomial (Fin (N + 1)) k)).comp
        (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k 0)) =
    algebraMap k (MvPolynomial (Fin (N + 1)) k) := by
  ext c
  rfl

instance instFiniteTypeHomogeneousSubmoduleMvPolynomial :
    Algebra.FiniteType (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k 0)
      (MvPolynomial (Fin (N + 1)) k) := by
  rw [← RingHom.finiteType_algebraMap]
  apply RingHom.FiniteType.of_comp_finiteType
    (f := algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k 0))
  rw [algebraMap_degreeZero_comp_algebraMap, RingHom.finiteType_algebraMap]
  infer_instance

lemma algebraMap_degreeZero_surjective :
    Function.Surjective
      (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k 0)) := by
  rintro ⟨p, hp⟩
  have h0 : p.totalDegree = 0 := by
    rcases eq_or_ne p 0 with rfl | hne
    · simp
    · exact (MvPolynomial.IsHomogeneous.totalDegree hp hne)
  refine ⟨p.coeff 0, ?_⟩
  apply Subtype.ext
  exact ((MvPolynomial.totalDegree_eq_zero_iff_eq_C).mp h0).symm

noncomputable def specDegreeZeroToSpec :
    Spec (CommRingCat.of (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k 0)) ⟶
      Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k 0)))

instance instIsClosedImmersionToK : IsClosedImmersion (specDegreeZeroToSpec k N) :=
  IsClosedImmersion.spec_of_surjective _ (algebraMap_degreeZero_surjective k N)

noncomputable def projToSpec :
    Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) ≫ specDegreeZeroToSpec k N

instance instIsSeparatedProjToK : IsSeparated (projToSpec k N) := by
  unfold projToSpec; infer_instance
instance instLocallyOfFiniteTypeProjToK : LocallyOfFiniteType (projToSpec k N) := by
  unfold projToSpec; infer_instance
instance instQuasiCompactProjToK : QuasiCompact (projToSpec k N) := by
  unfold projToSpec; infer_instance

end ProjectiveModel
end Desingularization.LogResolution.SchemeModels
