import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.AwayToFunctionField
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimes
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure

open DirectSum HomogeneousLocalization Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationUniqueness

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] {N : ℕ} {i : Fin (N + 1)} {K : Type u} [Field K] [Algebra R K]
  {ρ : Away (totalDegreeGrading R N) (MvPolynomial.X i) →+* K}

theorem imageOfChartVariable_ne_zero : imageOfChartVariable (i := i) (ρ := ρ) ≠ 0 := by
  intro h
  have h2 := evalOne_imageOfChartVariable (i := i) (ρ := ρ)
  rw [h] at h2
  simp at h2

theorem isIntegral_proj_range_toUnivariatePolynomial : IsIntegral (Proj (homogeneousIntegralClosureGrading (univariateGrading R K) (toUnivariatePolynomial i ρ).range)) :=
  isIntegral_proj_of_ne_zero _ one_pos imageOfChartVariable_mem imageOfChartVariable_ne_zero

theorem mem_basicOpen_imageOfChartVariable : haveI := isIntegral_proj_range_toUnivariatePolynomial (i := i) (ρ := ρ)
    genericPoint (Proj (homogeneousIntegralClosureGrading (univariateGrading R K) (toUnivariatePolynomial i ρ).range)) ∈
      Proj.basicOpen (homogeneousIntegralClosureGrading (univariateGrading R K) (toUnivariatePolynomial i ρ).range) (imageOfChartVariable (i := i) (ρ := ρ)) := by
  haveI := isIntegral_proj_range_toUnivariatePolynomial (i := i) (ρ := ρ)
  refine genericPoint_mem_of_mem (x := projectiveSpectrumBot _ one_pos imageOfChartVariable_mem imageOfChartVariable_ne_zero) ?_
  show imageOfChartVariable ∉ (⊥ : HomogeneousIdeal _)
  intro h
  have h1 : imageOfChartVariable (i := i) (ρ := ρ) ∈ (⊥ : HomogeneousIdeal (homogeneousIntegralClosureGrading (univariateGrading R K) (toUnivariatePolynomial i ρ).range)).toIdeal := h
  rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at h1
  exact imageOfChartVariable_ne_zero h1

noncomputable def chartToFunctionField : haveI := isIntegral_proj_range_toUnivariatePolynomial (i := i) (ρ := ρ)
    Away (homogeneousIntegralClosureGrading (univariateGrading R K) (toUnivariatePolynomial i ρ).range) (imageOfChartVariable (i := i) (ρ := ρ)) →+*
      (Proj (homogeneousIntegralClosureGrading (univariateGrading R K) (toUnivariatePolynomial i ρ).range)).functionField :=
  haveI := isIntegral_proj_range_toUnivariatePolynomial (i := i) (ρ := ρ)
  (Proj.awayToSection _ _ ≫ (Proj (homogeneousIntegralClosureGrading (univariateGrading R K) (toUnivariatePolynomial i ρ).range)).presheaf.germ _ _ mem_basicOpen_imageOfChartVariable).hom

noncomputable abbrev projMapToProjectiveSpace : Proj (homogeneousIntegralClosureGrading (univariateGrading R K) (toUnivariatePolynomial i ρ).range) ⟶ Proj (totalDegreeGrading R N) :=
  ProjMap.map (toHomogeneousIntegralClosure (toUnivariatePolynomial i ρ) (toUnivariatePolynomial_mem i ρ)) (irrelevant_le_radical_map_irrelevant _ _)

theorem fromSpecStalk_genericPoint_proj_comp_eq : haveI := isIntegral_proj_range_toUnivariatePolynomial (i := i) (ρ := ρ)
    (Proj (homogeneousIntegralClosureGrading (univariateGrading R K) (toUnivariatePolynomial i ρ).range)).fromSpecStalk (genericPoint _) ≫ projMapToProjectiveSpace (i := i) (ρ := ρ) =
      Spec.map (CommRingCat.ofHom (chartToFunctionField.comp (Away.map (toHomogeneousIntegralClosure (toUnivariatePolynomial i ρ) (toUnivariatePolynomial_mem i ρ)) (MvPolynomial.X i)))) ≫
        Proj.awayι (totalDegreeGrading R N) (MvPolynomial.X i) (X_mem_totalDegreeGrading_one R N i) one_pos := by
  haveI := isIntegral_proj_range_toUnivariatePolynomial (i := i) (ρ := ρ)
  have hD := Proj.isAffineOpen_basicOpen (homogeneousIntegralClosureGrading (univariateGrading R K) (toUnivariatePolynomial i ρ).range) _ (imageOfChartVariable_mem (i := i) (ρ := ρ)) one_pos
  rw [fromSpecStalk_genericPoint_eq_germ hD mem_basicOpen_imageOfChartVariable, isAffineOpen_basicOpen_fromSpec (imageOfChartVariable_mem (i := i) (ρ := ρ)) one_pos, Category.assoc, Category.assoc,
    ProjMap.awayι_comp_map (toHomogeneousIntegralClosure (toUnivariatePolynomial i ρ) (toUnivariatePolynomial_mem i ρ)) (irrelevant_le_radical_map_irrelevant _ _) one_pos (MvPolynomial.X i) (X_mem_totalDegreeGrading_one R N i),
    ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  rfl

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure
