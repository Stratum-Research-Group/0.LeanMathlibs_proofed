import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.HomogeneousIntegralClosureFinite
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ProjOfFiniteTypeProjective
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.FiniteNormalization

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure DirectSum HomogeneousLocalization Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange

attribute [local instance] MvPolynomial.gradedAlgebra

section
variable {R : Type u} [CommRing R] {N : ℕ} {i : Fin (N + 1)} {K : Type u} [Field K] [Algebra R K]
  {ρ : Away (Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.totalDegreeGrading R N) (MvPolynomial.X i) →+* K}

set_option backward.isDefEq.respectTransparency.types false in
theorem projMapToProjectiveSpace_comp_toSpec : projMapToProjectiveSpace (i := i) (ρ := ρ) ≫ projectiveSpaceOfDim.toSpec R N =
    Proj.toSpecZero (homogeneousIntegralClosureGrading (univariateGrading R K) (toUnivariatePolynomial i ρ).range) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (homogeneousIntegralClosureGrading (univariateGrading R K) (toUnivariatePolynomial i ρ).range 0))) := by
  haveI := isIntegral_proj_range_toUnivariatePolynomial (i := i) (ρ := ρ)
  let ι := Proj.awayι (homogeneousIntegralClosureGrading (univariateGrading R K) (toUnivariatePolynomial i ρ).range) (imageOfChartVariable (i := i) (ρ := ρ)) imageOfChartVariable_mem one_pos
  haveI : IsDominant ι := ⟨by
    rw [DenseRange, ← Scheme.Hom.coe_opensRange, Proj.opensRange_awayι]
    exact (Proj.basicOpen _ _).isOpen.dense ⟨_, mem_basicOpen_imageOfChartVariable⟩⟩
  refine ext_of_isDominant_of_isSeparated (terminal.from _) (terminal.hom_ext _ _) ι ?_
  rw [← Category.assoc, ProjMap.awayι_comp_map (toHomogeneousIntegralClosure (toUnivariatePolynomial i ρ) (toUnivariatePolynomial_mem i ρ)) (irrelevant_le_radical_map_irrelevant _ _) one_pos
      (MvPolynomial.X i) (Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.X_mem_totalDegreeGrading_one R N i), Category.assoc, projectiveSpaceOfDim.toSpec, Proj.awayι_toSpecZero_assoc,
    ← Category.assoc ι, Proj.awayι_toSpecZero, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext r
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply]
  change val (HomogeneousLocalization.map _ _ (HomogeneousLocalization.mk _)) =
    val (HomogeneousLocalization.mk _)
  rw [HomogeneousLocalization.map_mk, val_mk, val_mk]
  congr 1
  · apply Subtype.ext
    rw [coe_toHomogeneousIntegralClosure]
    change toUnivariatePolynomial i ρ (MvPolynomial.C r) = algebraMap R (MvPolynomial Unit K) r
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  · apply Subtype.ext
    exact map_one _

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.FiniteNormalization
