import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ReesGradedHomOfMapLe
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ProjectiveSpaceBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ReesAlgebraGradedHom
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.AwayChartBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.BlowupGenericFiber
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ReesAlgebraCharts

open Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] {N d M K : ℕ} (g : Fin M → MvPolynomial (Fin (N + 1)) R)
  (e : Fin (K + 1) ≃ Fin (N + 1) × Fin M)

noncomputable abbrev chartRing (R : Type u) [CommRing R] (N : ℕ) (i : Fin (N + 1)) :=
  awayChartRing R N (MvPolynomial.X i)

noncomputable abbrev dehomogenizeAtVar (i : Fin (N + 1)) : MvPolynomial (Fin (N + 1)) R →+* chartRing R N i :=
  dehomogenize R N (X_mem_totalDegreeGrading_one R N i)

noncomputable def chartIdeal (i : Fin (N + 1)) : Ideal (chartRing R N i) :=
  Ideal.span (Set.range fun k => dehomogenizeAtVar i (g k))

theorem dehomogenizeAtVar_mem_chartIdeal (i : Fin (N + 1)) (k : Fin M) : dehomogenizeAtVar i (g k) ∈ chartIdeal g i :=
  Ideal.subset_span ⟨k, rfl⟩

noncomputable def dehomogenizedProductGen (i : Fin (N + 1)) (c : Fin (K + 1)) : chartIdeal g i :=
  ⟨dehomogenizeAtVar i (MvPolynomial.X (e c).1 * g (e c).2), by
    rw [map_mul]; exact Ideal.mul_mem_left _ _ (dehomogenizeAtVar_mem_chartIdeal g i _)⟩

noncomputable def constToRees (i : Fin (N + 1)) : R →+* reesAlgebra (chartIdeal g i) :=
  (algebraMap (chartRing R N i) (reesAlgebra (chartIdeal g i))).comp (algebraMapAway R N (MvPolynomial.X i))

noncomputable def ringHomToRees (i : Fin (N + 1)) : MvPolynomial (Fin (K + 1)) R →+* reesAlgebra (chartIdeal g i) :=
  MvPolynomial.eval₂Hom (constToRees g i) fun c => Desingularization.Blowup.reesGenerator (chartIdeal g i) (dehomogenizedProductGen g e i c)

noncomputable def gradedHomToRees (i : Fin (N + 1)) : totalDegreeGrading R K →+*ᵍ Desingularization.Blowup.reesGrading (chartIdeal g i) where
  __ := ringHomToRees g e i
  map_mem {_ _} hp := eval₂_mem_of_isHomogeneous (constToRees g i)
    (fun _ => Desingularization.Blowup.algebraMap_mem_reesGrading_zero _ _) _ (fun _ => Desingularization.Blowup.reesGenerator_mem_reesGrading _ _)
    ((MvPolynomial.mem_homogeneousSubmodule _ _).1 hp)

theorem gradedHomToRees_apply (i : Fin (N + 1)) (p : MvPolynomial (Fin (K + 1)) R) :
    gradedHomToRees g e i p = ringHomToRees g e i p := rfl

theorem gradedHomToRees_X (i : Fin (N + 1)) (c : Fin (K + 1)) :
    gradedHomToRees g e i (MvPolynomial.X c) = Desingularization.Blowup.reesGenerator (chartIdeal g i) (dehomogenizedProductGen g e i c) := by
  simp [gradedHomToRees_apply, ringHomToRees]

theorem gradedHomToRees_C (i : Fin (N + 1)) (r : R) : gradedHomToRees g e i (MvPolynomial.C r) = constToRees g i r := by
  simp [gradedHomToRees_apply, ringHomToRees]

theorem dehomogenizeAtVar_X_self (i : Fin (N + 1)) : dehomogenizeAtVar (R := R) i (MvPolynomial.X i) = 1 :=
  dehomogenize_self R N (X_mem_totalDegreeGrading_one R N i)

theorem irrelevant_le_map_gradedHomToRees (i : Fin (N + 1)) :
    HomogeneousIdeal.irrelevant (Desingularization.Blowup.reesGrading (chartIdeal g i)) ≤
      (HomogeneousIdeal.irrelevant (totalDegreeGrading R K)).map (gradedHomToRees g e i) := by
  intro b hb
  have h1 := Desingularization.Blowup.reesGrading_irrelevant_le_span (chartIdeal g i) hb
  show b ∈ (HomogeneousIdeal.irrelevant (totalDegreeGrading R K)).toIdeal.map (gradedHomToRees g e i)
  refine (Ideal.span_le.2 ?_) h1
  rintro _ ⟨⟨a, ha⟩, rfl⟩
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    have hc : Desingularization.Blowup.reesGenerator (chartIdeal g i) ⟨dehomogenizeAtVar i (g k), Ideal.subset_span ⟨k, rfl⟩⟩ =
        gradedHomToRees g e i (MvPolynomial.X (e.symm (i, k))) := by
      rw [gradedHomToRees_X]
      apply Subtype.ext
      simp [dehomogenizedProductGen, dehomogenizeAtVar_X_self]
    rw [hc]
    exact Ideal.mem_map_of_mem _
      (HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (X_mem_totalDegreeGrading_one R K _))
  | zero =>
    have : Desingularization.Blowup.reesGenerator (chartIdeal g i) ⟨0, Submodule.zero_mem _⟩ = 0 := by
      apply Subtype.ext; simp
    rw [this]; exact Ideal.zero_mem _
  | add x y hx hy ihx ihy =>
    have : Desingularization.Blowup.reesGenerator (chartIdeal g i) ⟨x + y, Submodule.add_mem _ hx hy⟩ =
        Desingularization.Blowup.reesGenerator (chartIdeal g i) ⟨x, hx⟩ + Desingularization.Blowup.reesGenerator (chartIdeal g i) ⟨y, hy⟩ := by
      apply Subtype.ext; simp
    rw [this]; exact Ideal.add_mem _ ihx ihy
  | smul r x hx ihx =>
    have : Desingularization.Blowup.reesGenerator (chartIdeal g i) ⟨r • x, Submodule.smul_mem _ r hx⟩ =
        algebraMap (chartRing R N i) (reesAlgebra (chartIdeal g i)) r * Desingularization.Blowup.reesGenerator (chartIdeal g i) ⟨x, hx⟩ := by
      apply Subtype.ext
      simp [Polynomial.C_mul_monomial]
    rw [this]; exact Ideal.mul_mem_left _ _ ihx

noncomputable def affineBlowupToProjectiveSpace (i : Fin (N + 1)) : Desingularization.Blowup.affineBlowup (chartIdeal g i) ⟶ projectiveSpaceOfDim R K :=
  Proj.map (gradedHomToRees g e i) (irrelevant_le_map_gradedHomToRees g e i)

section

variable (i j : Fin (N + 1))

noncomputable abbrev chartIntersectionRing (R : Type u) [CommRing R] (N : ℕ) (i j : Fin (N + 1)) :=
  Away (totalDegreeGrading R N) (MvPolynomial.X i * MvPolynomial.X j)

noncomputable abbrev chartToIntersectionFirst : chartRing R N i →+* chartIntersectionRing R N i j := awayMap (totalDegreeGrading R N) (X_mem_totalDegreeGrading_one R N j) rfl

noncomputable abbrev chartIdealOnIntersection : Ideal (chartIntersectionRing R N i j) := (chartIdeal g i).map (chartToIntersectionFirst i j)

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ReesAlgebraCharts
