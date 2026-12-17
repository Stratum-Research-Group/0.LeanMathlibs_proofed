import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ProjectiveSpaceBlowupProjOver
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ClosedImmersionOfSurjectiveGradedMap
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization Polynomial

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveBlowup

open Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup

variable {R S : Type u} [CommRing R] [CommRing S]

theorem map_mem_reesAlgebra_map (φ : R →+* S) (I : Ideal R) (p : reesAlgebra I) :
    Polynomial.map φ (p : R[X]) ∈ reesAlgebra (I.map φ) := by
  intro i
  rw [Polynomial.coeff_map, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ (p.2 i)

noncomputable def reesRingHom (φ : R →+* S) (I : Ideal R) :
    reesAlgebra I →+* reesAlgebra (I.map φ) :=
  RingHom.codRestrict ((Polynomial.mapRingHom φ).comp (reesAlgebra I).val.toRingHom)
    (reesAlgebra (I.map φ)) (map_mem_reesAlgebra_map φ I)

@[simp] theorem reesRingHom_coe (φ : R →+* S) (I : Ideal R) (p : reesAlgebra I) :
    ((reesRingHom φ I p : reesAlgebra (I.map φ)) : S[X]) = Polynomial.map φ (p : R[X]) := rfl

noncomputable def reesGradedHom (φ : R →+* S) (I : Ideal R) :
    Desingularization.Blowup.reesGrading I →+*ᵍ Desingularization.Blowup.reesGrading (I.map φ) where
  __ := reesRingHom φ I
  map_mem {n p} hp := by
    rw [Desingularization.Blowup.mem_reesGrading_iff_coeff] at hp ⊢
    intro i hi
    simp [hp i hi]

theorem reesGradedHom_apply (φ : R →+* S) (I : Ideal R) (p : reesAlgebra I) :
    reesGradedHom φ I p = reesRingHom φ I p := rfl

set_option backward.isDefEq.respectTransparency false in
theorem projMap_reesGradedHom_comp_toSpec (φ : R →+* S) (I : Ideal R)
    (hρ : HomogeneousIdeal.irrelevant (Desingularization.Blowup.reesGrading (I.map φ)) ≤
      (HomogeneousIdeal.irrelevant (Desingularization.Blowup.reesGrading I)).map (reesGradedHom φ I)) :
    Proj.map (reesGradedHom φ I) hρ ≫ Desingularization.Blowup.AffineBlowup.toSpec I =
      Desingularization.Blowup.AffineBlowup.toSpec (I.map φ) ≫ Spec.map (CommRingCat.ofHom φ) := by
  refine (Proj.mapAffineOpenCover _ hρ).openCover.hom_ext _ _ fun s => ?_
  obtain ⟨i, a, ha⟩ := s
  change Proj.awayι _ (reesGradedHom φ I a) (GradedRingHom.map_mem _ ha) i.2 ≫ _ =
    Proj.awayι _ (reesGradedHom φ I a) (GradedRingHom.map_mem _ ha) i.2 ≫ _
  rw [Proj.awayι_comp_map_assoc (reesGradedHom φ I) hρ i.2 a ha]
  simp only [Desingularization.Blowup.AffineBlowup.toSpec]
  rw [Proj.awayι_toSpecZero_assoc, Category.assoc, Proj.awayι_toSpecZero_assoc]
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext r
  simp only [RingHom.comp_apply, fromZeroRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    HomogeneousLocalization.Away.map, HomogeneousLocalization.map_mk, val_mk]
  have : reesGradedHom φ I (Desingularization.Blowup.reesDegreeZeroEquiv I r : reesAlgebra I) =
      (Desingularization.Blowup.reesDegreeZeroEquiv (I.map φ) (φ r) : reesAlgebra (I.map φ)) := by
    apply Subtype.ext
    rw [reesGradedHom_apply, reesRingHom_coe, Desingularization.Blowup.reesDegreeZeroEquiv_coe_coe, Desingularization.Blowup.reesDegreeZeroEquiv_coe_coe,
      Polynomial.map_C]
  congr 1
  apply Subtype.ext
  simp

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveBlowup
