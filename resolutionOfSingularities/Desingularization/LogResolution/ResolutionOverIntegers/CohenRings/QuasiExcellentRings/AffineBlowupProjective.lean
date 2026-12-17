import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompleteLocalResolutionReduction
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ProjOfFiniteTypeProjective
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.BlowupSequenceProjective
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

theorem algebraMap_reesGrading_zero {R : Type u} [CommRing R] (I : Ideal R) (r : R) :
    algebraMap R (Desingularization.Blowup.reesGrading I 0) r = Desingularization.Blowup.reesDegreeZeroEquiv I r := by
  apply Subtype.ext
  apply Subtype.ext
  simp

theorem isProjectiveOver_affineBlowup_toSpec {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R) :
    IsProjectiveOver (Desingularization.Blowup.AffineBlowup.toSpec I) := by
  have hfin : Module.Finite R (Desingularization.Blowup.reesGrading I 0) := by
    refine Module.Finite.of_surjective (Algebra.linearMap R _) ?_
    intro x
    obtain ⟨r, hr⟩ := (Desingularization.Blowup.reesDegreeZeroEquiv I).surjective x
    exact ⟨r, by rw [Algebra.linearMap_apply, algebraMap_reesGrading_zero, hr]⟩
  have h := NormalizationAndResolution.projOfFiniteTypeIsProjective (R := R) (A := reesAlgebra I) (Desingularization.Blowup.reesGrading I) inferInstance hfin
  have heq : Desingularization.Blowup.AffineBlowup.toSpec I = Proj.toSpecZero (Desingularization.Blowup.reesGrading I) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (Desingularization.Blowup.reesGrading I 0))) := by
    rw [Desingularization.Blowup.AffineBlowup.toSpec_eq_toSpecZero_comp]
    congr 3
  rw [heq]
  exact h

theorem blowupOfAffineIsProjective : BlowupOfAffineIsProjective.{u} := by
  intro R _ _ X' b J hb
  obtain ⟨I, hI⟩ : ∃ I : Ideal R, Desingularization.Blowup.specIdealSheaf I = J := by
    refine ⟨Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
      (J.ideal ⟨⊤, isAffineOpen_top _⟩), ?_⟩
    refine Scheme.IdealSheafData.ext_of_isAffine ?_
    rw [Desingularization.Blowup.specIdealSheaf_ideal_top, Ideal.map_map, ← CommRingCat.hom_comp, Iso.hom_inv_id,
      CommRingCat.hom_id, Ideal.map_id]
  have h2 : Desingularization.Blowup.IsBlowupAlongIdealSheaf (Desingularization.Blowup.AffineBlowup.toSpec I) J := by
    rw [← hI]
    exact Desingularization.Blowup.isBlowupAlongIdealSheaf_affineBlowup_toSpec I
  obtain ⟨e, he⟩ := hb.exists_iso h2
  rw [← he]
  exact NormalizationAndResolution.ProjectiveComposition.isProjectiveOver_iso_hom_comp _ e (isProjectiveOver_affineBlowup_toSpec I)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
