import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Mathlib.NumberTheory.NumberField.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ProjOfFiniteTypeProjective
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ProjectiveSpaceFinite.ProjRestrictScalarsGrading

set_option backward.isDefEq.respectTransparency false in
theorem map_comp_toSpecZero {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℕ → σ} {ℬ : ℕ → τ}
    [GradedRing 𝒜] [GradedRing ℬ] (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (φ : 𝒜 0 →+* ℬ 0) (hφ : ∀ x, (φ x : B) = f x) :
    Proj.map f hf ≫ Proj.toSpecZero 𝒜 = Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom φ) := by
  refine (Proj.mapAffineOpenCover f hf).openCover.hom_ext _ _ fun s ↦ ?_
  simp only [Scheme.AffineOpenCover.openCover_f, Proj.mapAffineOpenCover_f]
  rw [Proj.awayι_comp_map_assoc f hf _ _ s.2.2, Proj.awayι_toSpecZero, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext x
  obtain ⟨x, hx⟩ := x
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  simp [HomogeneousLocalization.fromZeroRingHom, HomogeneousLocalization.Away.map,
    HomogeneousLocalization.map_mk, hφ]

attribute [local instance] MvPolynomial.gradedAlgebra

section

variable (B R : Type u) [CommRing B] [CommRing R] [Algebra B R] (N : ℕ)

abbrev totalDegreeGrading : ℕ → Submodule R (MvPolynomial (Fin (N + 1)) R) :=
  MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R

noncomputable def restrictScalarsGrading (n : ℕ) : Submodule B (MvPolynomial (Fin (N + 1)) R) := (totalDegreeGrading R N n).restrictScalars B

theorem mem_restrictScalarsGrading_iff {n : ℕ} {x : MvPolynomial (Fin (N + 1)) R} : x ∈ restrictScalarsGrading B R N n ↔ x ∈ totalDegreeGrading R N n := Iff.rfl

instance instGradedMonoidRestrictScalarsGrading : SetLike.GradedMonoid (restrictScalarsGrading B R N) where
  one_mem := (inferInstance : SetLike.GradedMonoid (totalDegreeGrading R N)).one_mem
  mul_mem _ _ _ _ ha hb := (inferInstance : SetLike.GradedMonoid (totalDegreeGrading R N)).mul_mem ha hb

theorem isInternal_restrictScalarsGrading : DirectSum.IsInternal (restrictScalarsGrading B R N) :=
  DirectSum.Decomposition.isInternal (totalDegreeGrading R N)

noncomputable instance instGradedAlgebraRestrictScalarsGrading : GradedAlgebra (restrictScalarsGrading B R N) :=
  (isInternal_restrictScalarsGrading B R N).gradedAlgebra

noncomputable def gradedIdRestrictScalarsToTotalDegree : restrictScalarsGrading B R N →+*ᵍ totalDegreeGrading R N where
  toRingHom := RingHom.id _
  map_mem h := h

noncomputable def gradedIdTotalDegreeToRestrictScalars : totalDegreeGrading R N →+*ᵍ restrictScalarsGrading B R N where
  toRingHom := RingHom.id _
  map_mem h := h

end

section

variable (B R : Type u) [CommRing B] [CommRing R] [Algebra B R] (N : ℕ)

theorem irrelevant_restrictScalarsGrading_le_map_irrelevant : HomogeneousIdeal.irrelevant (restrictScalarsGrading B R N) ≤
    (HomogeneousIdeal.irrelevant (totalDegreeGrading R N)).map (gradedIdTotalDegreeToRestrictScalars B R N) := by
  rw [HomogeneousIdeal.irrelevant_le]
  intro i hi x hx
  exact Ideal.mem_map_of_mem (gradedIdTotalDegreeToRestrictScalars B R N) (HomogeneousIdeal.mem_irrelevant_of_mem (𝒜 := totalDegreeGrading R N) hi hx)

theorem irrelevant_totalDegreeGrading_le_map_irrelevant : HomogeneousIdeal.irrelevant (totalDegreeGrading R N) ≤
    (HomogeneousIdeal.irrelevant (restrictScalarsGrading B R N)).map (gradedIdRestrictScalarsToTotalDegree B R N) := by
  rw [HomogeneousIdeal.irrelevant_le]
  intro i hi x hx
  exact Ideal.mem_map_of_mem (gradedIdRestrictScalarsToTotalDegree B R N) (HomogeneousIdeal.mem_irrelevant_of_mem (𝒜 := restrictScalarsGrading B R N) hi hx)

noncomputable def toProjRestrictScalarsGrading : projectiveSpaceOfDim R N ⟶ Proj (restrictScalarsGrading B R N) := Proj.map (gradedIdRestrictScalarsToTotalDegree B R N) (irrelevant_totalDegreeGrading_le_map_irrelevant B R N)

set_option backward.isDefEq.respectTransparency false in
instance instIsIsoToProjRestrictScalarsGrading : IsIso (toProjRestrictScalarsGrading B R N) := by
  refine ⟨Proj.map (gradedIdTotalDegreeToRestrictScalars B R N) (irrelevant_restrictScalarsGrading_le_map_irrelevant B R N), ?_, ?_⟩
  · rw [toProjRestrictScalarsGrading, ← Proj.map_comp]; exact Proj.map_id
  · rw [toProjRestrictScalarsGrading, ← Proj.map_comp]; exact Proj.map_id

noncomputable def gradeZeroRestrictScalarsToTotalDegree : restrictScalarsGrading B R N 0 →+* totalDegreeGrading R N 0 where
  toFun x := ⟨x.1, x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

set_option backward.isDefEq.respectTransparency false in
theorem toProjRestrictScalarsGrading_comp_toSpecZero : toProjRestrictScalarsGrading B R N ≫ Proj.toSpecZero (restrictScalarsGrading B R N) =
    Proj.toSpecZero (totalDegreeGrading R N) ≫ Spec.map (CommRingCat.ofHom (gradeZeroRestrictScalarsToTotalDegree B R N)) :=
  map_comp_toSpecZero _ _ _ fun _ ↦ rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.ProjectiveSpaceFinite.ProjRestrictScalarsGrading
