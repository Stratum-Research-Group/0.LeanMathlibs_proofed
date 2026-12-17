import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.AwayChartBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimes
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange

attribute [local instance] MvPolynomial.gradedAlgebra

theorem irrelevant_le_span_X (S : Type u) [CommRing S] (N : ℕ) :
    (HomogeneousIdeal.irrelevant (totalDegreeGrading S N)).toIdeal ≤
      Ideal.span (Set.range (MvPolynomial.X : Fin (N + 1) → MvPolynomial (Fin (N + 1)) S)) := by
  classical
  intro z hz
  rw [← DirectSum.sum_support_decompose (totalDegreeGrading S N) z]
  refine Ideal.sum_mem _ fun c _ => ?_
  by_cases hc0 : c = 0
  · subst hc0
    convert Ideal.zero_mem _
    exact hz
  · have hmem : ((DirectSum.decompose (totalDegreeGrading S N) z c : MvPolynomial (Fin (N + 1)) S)).IsHomogeneous c :=
      (MvPolynomial.mem_homogeneousSubmodule _ _).1 (SetLike.coe_mem _)
    rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
    intro m hm
    have hdeg := hmem (MvPolynomial.mem_support_iff.mp hm)
    by_contra h
    push Not at h
    have : m = 0 := Finsupp.ext fun i => h i (Set.mem_univ i)
    subst this
    simp at hdeg
    exact hc0 hdeg.symm

variable {R R' : Type u} [CommRing R] [CommRing R'] (φ : R →+* R') (N : ℕ)

theorem irrelevant_le_map_mapGradedRingHom : HomogeneousIdeal.irrelevant (totalDegreeGrading R' N) ≤
    (HomogeneousIdeal.irrelevant (totalDegreeGrading R N)).map (mapGradedRingHom φ N) := by
  intro b hb
  have h1 := irrelevant_le_span_X R' N hb
  show b ∈ (HomogeneousIdeal.irrelevant (totalDegreeGrading R N)).toIdeal.map (mapGradedRingHom φ N)
  refine (Ideal.span_le.2 ?_) h1
  rintro _ ⟨j, rfl⟩
  have hj : (MvPolynomial.X j : MvPolynomial (Fin (N + 1)) R) ∈
      HomogeneousIdeal.irrelevant (totalDegreeGrading R N) :=
    HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (X_mem_totalDegreeGrading_one R N j)
  have h2 := Ideal.mem_map_of_mem (mapGradedRingHom φ N) hj
  simpa [mapGradedRingHom_apply] using h2

noncomputable abbrev projectiveSpaceBaseChangeMap : projectiveSpaceOfDim R' N ⟶ projectiveSpaceOfDim R N := Proj.map (mapGradedRingHom φ N) (irrelevant_le_map_mapGradedRingHom φ N)

theorem awayι_comp_toSpec (S : Type u) [CommRing S] (N : ℕ) {y : MvPolynomial (Fin (N + 1)) S}
    (hy : y ∈ totalDegreeGrading S N 1) :
    Proj.awayι (totalDegreeGrading S N) y hy one_pos ≫ projectiveSpaceOfDim.toSpec S N =
      Spec.map (CommRingCat.ofHom (algebraMapAway S N y)) := by
  rw [projectiveSpaceOfDim.toSpec, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R R' : Type u} [CommRing R] [CommRing R'] (φ : R →+* R') (N : ℕ)

noncomputable def chartOpenCover (R : Type u) [CommRing R] (N : ℕ) : (projectiveSpaceOfDim R N).OpenCover :=
  (Proj.affineOpenCoverOfIrrelevantLESpan (totalDegreeGrading R N) (fun j => MvPolynomial.X j) (m := fun _ => 1)
    (X_mem_totalDegreeGrading_one R N) (fun _ => one_pos) (by simpa using irrelevant_le_span_X R N)).openCover

theorem isPullback_projectiveSpaceOfDim : IsPullback (projectiveSpaceBaseChangeMap φ N) (projectiveSpaceOfDim.toSpec R' N) (projectiveSpaceOfDim.toSpec R N)
    (Spec.map (CommRingCat.ofHom φ)) := by
  let _ := φ.toAlgebra
  refine Scheme.isPullback_of_openCover _ _ _ _ (chartOpenCover R N) fun (i : Fin (N + 1)) => ?_
  have hy := X_mem_totalDegreeGrading_one R N i
  have hO : IsPullback (Proj.awayι (totalDegreeGrading R' N) (mapGradedRingHom φ N (MvPolynomial.X i)) (mapGradedRingHom_mem_totalDegreeGrading_one φ N hy) one_pos)
      (Spec.map (CommRingCat.ofHom (awayMapOfBaseChange φ N))) (projectiveSpaceBaseChangeMap φ N)
      (Proj.awayι (totalDegreeGrading R N) (MvPolynomial.X i) hy one_pos) :=
    (IsOpenImmersion.isPullback _ _ _ _
      (Proj.awayι_comp_map (mapGradedRingHom φ N) (irrelevant_le_map_mapGradedRingHom φ N) one_pos (MvPolynomial.X i) hy)
      (by rw [Proj.opensRange_awayι, Proj.opensRange_awayι]; rfl)).flip
  have hS := isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_awayChartRing (R' := R') N hy)
  refine hS.of_iso hO.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom]
    exact hO.isoPullback_hom_snd.symm
  · simp only [Iso.refl_hom, Category.comp_id]
    change _ = hO.isoPullback.hom ≫ pullback.fst _ _ ≫ projectiveSpaceOfDim.toSpec R' N
    rw [hO.isoPullback_hom_fst_assoc, awayι_comp_toSpec]
  · simp only [Iso.refl_hom, Category.comp_id]
    exact (awayι_comp_toSpec R N hy).symm
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange
