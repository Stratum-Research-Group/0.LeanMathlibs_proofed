import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.UnivariatePolynomialOfChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.FinitenessOfNormalization
import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimes
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationProjectivityConditions
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure

open DirectSum HomogeneousLocalization Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange

attribute [local instance] MvPolynomial.gradedAlgebra

theorem fromSpecStalk_genericPoint_eq_germ {X : Scheme.{u}} [IsIntegral X] {U : X.Opens} (hU : IsAffineOpen U)
    (h : genericPoint X ∈ U) :
    X.fromSpecStalk (genericPoint X) = Spec.map (X.presheaf.germ U _ h) ≫ hU.fromSpec :=
  (hU.fromSpecStalk_eq_fromSpecStalk h).symm

theorem isAffineOpen_basicOpen_fromSpec {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] {f : A} {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d) :
    (Proj.isAffineOpen_basicOpen 𝒜 f hf hd).fromSpec =
      Spec.map (Proj.awayToSection 𝒜 f) ≫ Proj.awayι 𝒜 f hf hd := by
  rw [← IsAffineOpen.isoSpec_inv_ι, ← Proj.basicOpenIsoSpec_inv_ι, ← Category.assoc]
  congr 1
  rw [← cancel_epi (IsAffineOpen.isoSpec (Proj.isAffineOpen_basicOpen 𝒜 f hf hd)).hom,
    Iso.hom_inv_id, IsAffineOpen.isoSpec_hom, ← Category.assoc]
  have key : (Proj.basicOpen 𝒜 f).toSpecΓ ≫ Spec.map (Proj.awayToSection 𝒜 f) =
      (Proj.basicOpenIsoSpec 𝒜 f hf hd).hom := by
    rw [Proj.basicOpenIsoSpec_hom]; rfl
  rw [key, Iso.hom_inv_id]

section
variable {R : Type u} [CommRing R] {N : ℕ} {Y : Scheme.{u}} [IsIntegral Y] (j : Y ⟶ projectiveSpaceOfDim R N)
  [IsClosedImmersion j] (i : Fin (N + 1))
  (hi : genericPoint Y ∈ j ⁻¹ᵁ Proj.basicOpen (totalDegreeGrading R N) (MvPolynomial.X i))

theorem isAffineOpen_basicOpen_X : IsAffineOpen (Proj.basicOpen (totalDegreeGrading R N) (MvPolynomial.X i)) :=
  Proj.isAffineOpen_basicOpen _ _ (X_mem_totalDegreeGrading_one R N i) one_pos

noncomputable def awayToFunctionField : Away (totalDegreeGrading R N) (MvPolynomial.X i) →+* Y.functionField :=
  (Proj.awayToSection (totalDegreeGrading R N) (MvPolynomial.X i) ≫
    j.appLE (Proj.basicOpen (totalDegreeGrading R N) (MvPolynomial.X i)) _ le_rfl ≫
      Y.presheaf.germ _ _ hi).hom

theorem fromSpecStalk_genericPoint_comp_eq_awayToFunctionField : Y.fromSpecStalk (genericPoint Y) ≫ j =
    Spec.map (CommRingCat.ofHom (awayToFunctionField j i hi)) ≫ Proj.awayι (totalDegreeGrading R N) (MvPolynomial.X i) (X_mem_totalDegreeGrading_one R N i) one_pos := by
  have hU := (isAffineOpen_basicOpen_X i).preimage j
  rw [fromSpecStalk_genericPoint_eq_germ hU hi, Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec j (isAffineOpen_basicOpen_X i) hU le_rfl,
    isAffineOpen_basicOpen_fromSpec, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  rfl

theorem exists_mul_awayToFunctionField_eq (β : Y.functionField) :
    ∃ a b, awayToFunctionField j i hi b ≠ 0 ∧ β * awayToFunctionField j i hi b = awayToFunctionField j i hi a := by
  have hU := (isAffineOpen_basicOpen_X i).preimage j
  haveI : Nonempty (j ⁻¹ᵁ Proj.basicOpen (totalDegreeGrading R N) (MvPolynomial.X i)) := ⟨⟨_, hi⟩⟩
  have hfr := functionField_isFractionRing_of_isAffineOpen Y _ hU
  obtain ⟨⟨x, y⟩, hxy⟩ :=
    IsLocalization.surj (nonZeroDivisors Γ(Y, j ⁻¹ᵁ Proj.basicOpen (totalDegreeGrading R N) (MvPolynomial.X i))) β
  have hA : IsIso (Proj.awayToSection (totalDegreeGrading R N) (MvPolynomial.X i)) :=
    (Proj.basicOpenIsoAway (totalDegreeGrading R N) (MvPolynomial.X i) (X_mem_totalDegreeGrading_one R N i) one_pos).isIso_hom
  have hs : Function.Surjective (Proj.awayToSection (totalDegreeGrading R N) (MvPolynomial.X i) ≫
      j.appLE (Proj.basicOpen (totalDegreeGrading R N) (MvPolynomial.X i)) _ le_rfl).hom := by
    rw [CommRingCat.hom_comp, RingHom.coe_comp, ← Scheme.Hom.app_eq_appLE]
    exact (j.app_surjective _ (isAffineOpen_basicOpen_X i)).comp (ConcreteCategory.bijective_of_isIso _).2
  obtain ⟨a, ha⟩ := hs x
  obtain ⟨b, hb⟩ := hs y.1
  have e : ∀ c z, (Proj.awayToSection (totalDegreeGrading R N) (MvPolynomial.X i) ≫
      j.appLE (Proj.basicOpen (totalDegreeGrading R N) (MvPolynomial.X i)) _ le_rfl).hom c = z →
      awayToFunctionField j i hi c = algebraMap _ Y.functionField z := by
    intro c z hc
    rw [← hc]
    rfl
  refine ⟨a, b, ?_, ?_⟩
  · rw [e b _ hb]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors y.2
  · rw [e a _ ha, e b _ hb]
    exact hxy
end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure
