import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.FunctionFieldModelProperties
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
namespace InitialFrames
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (k : Type u) [Field k] (N : ℕ)

lemma algebraMap_comp_algebraMap_degree_zero :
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
  rw [algebraMap_comp_algebraMap_degree_zero, RingHom.finiteType_algebraMap]
  infer_instance

lemma algebraMap_degree_zero_surjective :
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

noncomputable def specDegreeZeroToSpecBaseField :
    Spec (CommRingCat.of (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k 0)) ⟶
      Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k 0)))

instance instIsClosedImmersionToK : IsClosedImmersion (specDegreeZeroToSpecBaseField k N) :=
  IsClosedImmersion.spec_of_surjective _ (algebraMap_degree_zero_surjective k N)

noncomputable def projToSpecBaseField :
    Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) ≫ specDegreeZeroToSpecBaseField k N

instance instIsSeparatedProjToK : IsSeparated (projToSpecBaseField k N) := by
  unfold projToSpecBaseField; infer_instance
instance instLocallyOfFiniteTypeProjToK : LocallyOfFiniteType (projToSpecBaseField k N) := by
  unfold projToSpecBaseField; infer_instance
instance instQuasiCompactProjToK : QuasiCompact (projToSpecBaseField k N) := by
  unfold projToSpecBaseField; infer_instance

variable {k N}

section
variable {X : Scheme.{u}} [IsIntegral X] (s : X ⟶ Spec (CommRingCat.of k))

noncomputable def baseFieldToFunctionField : k →+* X.functionField :=
  (X.presheaf.germ ⊤ (genericPoint X) trivial).hom.comp
    (s.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)

noncomputable def modelOfStructureMorphism [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s] :
    @FunctionFieldModel X _ k X.functionField _ _ (baseFieldToFunctionField s).toAlgebra :=
  @FunctionFieldModel.mk X _ k X.functionField _ _ (baseFieldToFunctionField s).toAlgebra s inferInstance inferInstance
    inferInstance
    (RingHom.id _) Function.bijective_id (fun _ => rfl)
end

end InitialFrames
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
