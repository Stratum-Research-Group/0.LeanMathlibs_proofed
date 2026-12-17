import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ReesAlgebraCharts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ReesAlgebraCharts

open Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] {N d M K : ℕ} (g : Fin M → MvPolynomial (Fin (N + 1)) R)
  (hg : ∀ k, g k ∈ totalDegreeGrading R N d) (e : Fin (K + 1) ≃ Fin (N + 1) × Fin M)

set_option backward.isDefEq.respectTransparency false in
theorem affineBlowupToProjectiveSpace_comp_toSpec (i : Fin (N + 1)) :
    affineBlowupToProjectiveSpace g e i ≫ projectiveSpaceOfDim.toSpec R K =
      Desingularization.Blowup.AffineBlowup.toSpec (chartIdeal g i) ≫ Spec.map (CommRingCat.ofHom (algebraMapAway R N (MvPolynomial.X i))) := by
  refine (fun (h : _) (_ : True) => h) ?_ ?_
  · refine (Proj.mapAffineOpenCover _ (irrelevant_le_map_gradedHomToRees g e i)).openCover.hom_ext _ _ fun s => ?_
    obtain ⟨k, a, ha⟩ := s
    change Proj.awayι _ (gradedHomToRees g e i a) (GradedRingHom.map_mem _ ha) k.2 ≫ _ =
      Proj.awayι _ (gradedHomToRees g e i a) (GradedRingHom.map_mem _ ha) k.2 ≫ _
    rw [affineBlowupToProjectiveSpace, Proj.awayι_comp_map_assoc (gradedHomToRees g e i) _ k.2 a ha]
    simp only [Desingularization.Blowup.AffineBlowup.toSpec, projectiveSpaceOfDim.toSpec]
    rw [Proj.awayι_toSpecZero_assoc, Category.assoc, Proj.awayι_toSpecZero_assoc]
    simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext r
    simp only [RingHom.comp_apply, fromZeroRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      HomogeneousLocalization.Away.map, HomogeneousLocalization.map_mk, val_mk]
    have : gradedHomToRees g e i (algebraMap R (totalDegreeGrading R K 0) r : MvPolynomial (Fin (K + 1)) R) =
        (Desingularization.Blowup.reesDegreeZeroEquiv (chartIdeal g i) (algebraMapAway R N (MvPolynomial.X i) r) : reesAlgebra (chartIdeal g i)) := by
      apply Subtype.ext
      rw [Desingularization.Blowup.reesDegreeZeroEquiv_coe_coe]
      have h1 : (algebraMap R (totalDegreeGrading R K 0) r : MvPolynomial (Fin (K + 1)) R) = MvPolynomial.C r := rfl
      rw [h1, gradedHomToRees_C]
      simp [constToRees]
    congr 1
    apply Subtype.ext
    simp
  · have _h := @Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveBlowup.chart.eq_1.{u}
    trivial

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ReesAlgebraCharts
