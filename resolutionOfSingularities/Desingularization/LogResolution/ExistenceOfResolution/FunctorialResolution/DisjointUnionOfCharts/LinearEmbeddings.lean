import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ClosedImmersionOfSurjectiveGradedMap
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ClosedImmersionOfSurjectiveGradedMapSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.DehomogenizationAwayCharts
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ProjectiveSpaceBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.LinearEmbeddings
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization

universe u

section

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R] {N K : ℕ} (σ : Fin (N + 1) → Fin (K + 1))
  (hσ : Function.Injective σ)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingCoords : Fin (K + 1) → MvPolynomial (Fin (N + 1)) R :=
  Function.extend σ MvPolynomial.X 0

include hσ in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingCoords_apply (i : Fin (N + 1)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingCoords R σ (σ i) = MvPolynomial.X i := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingCoords, hσ.extend_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingCoords_apply_of_not_mem_range (k : Fin (K + 1)) (hk : k ∉ Set.range σ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingCoords R σ k = 0 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingCoords, Function.extend_apply' _ _ _ (by simpa using hk)]
  rfl

include hσ in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingCoords_isHomogeneous (k : Fin (K + 1)) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingCoords R σ k).IsHomogeneous 1 := by
  by_cases h : k ∈ Set.range σ
  · obtain ⟨i, rfl⟩ := h
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingCoords_apply R σ hσ]
    exact MvPolynomial.isHomogeneous_X _ _
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingCoords_apply_of_not_mem_range R σ k h]
    exact MvPolynomial.isHomogeneous_zero _ _ _

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingHom : _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.totalDegreeGrading R K →+*ᵍ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.totalDegreeGrading R N where
  toRingHom := (MvPolynomial.aeval (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingCoords R σ)).toRingHom
  map_mem {n x} hx := by
    rw [MvPolynomial.mem_homogeneousSubmodule] at hx ⊢
    simpa using hx.aeval (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingCoords R σ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingCoords_isHomogeneous R σ hσ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingHom_apply (x : MvPolynomial (Fin (K + 1)) R) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingHom R σ hσ x = MvPolynomial.aeval (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingCoords R σ) x := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingHom_X (i : Fin (N + 1)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingHom R σ hσ (MvPolynomial.X (σ i)) = MvPolynomial.X i := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingHom_apply, MvPolynomial.aeval_X, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingCoords_apply R σ hσ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingHom_X_of_not_mem_range (k : Fin (K + 1)) (hk : k ∉ Set.range σ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingHom R σ hσ (MvPolynomial.X k) = 0 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingHom_apply, MvPolynomial.aeval_X, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingCoords_apply_of_not_mem_range R σ k hk]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingHom_C (c : R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingHom R σ hσ (MvPolynomial.C c) = MvPolynomial.C c := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingHom_apply, MvPolynomial.aeval_C]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingHom_surjective : Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingHom R σ hσ) := fun p =>
  ⟨MvPolynomial.rename σ p, by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingHom_apply, MvPolynomial.aeval_rename]
    have : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingCoords R σ ∘ σ = MvPolynomial.X := funext fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingCoords_apply R σ hσ i
    rw [this, MvPolynomial.aeval_X_left_apply]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.irrelevant_le_map_linearEmbeddingHom : HomogeneousIdeal.irrelevant (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.totalDegreeGrading R N) ≤
    (HomogeneousIdeal.irrelevant (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.totalDegreeGrading R K)).map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingHom R σ hσ) := by
  intro b hb
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.irrelevant_le_span_X R N hb
  show b ∈ (HomogeneousIdeal.irrelevant (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.totalDegreeGrading R K)).toIdeal.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingHom R σ hσ)
  refine (Ideal.span_le.2 ?_) h1
  rintro _ ⟨j, rfl⟩
  have hj : (MvPolynomial.X (σ j) : MvPolynomial (Fin (K + 1)) R) ∈
      HomogeneousIdeal.irrelevant (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.totalDegreeGrading R K) :=
    HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.X_mem_totalDegreeGrading_one R K (σ j))
  have h2 := Ideal.mem_map_of_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingHom R σ hσ) hj
  rwa [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingHom_X] at h2

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbedding : _root_.Desingularization.LogResolution.ExistenceOfResolution.projectiveSpaceOfDim R N ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.projectiveSpaceOfDim R K := Proj.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingHom R σ hσ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.irrelevant_le_map_linearEmbeddingHom R σ hσ)

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.isClosedImmersion_linearEmbedding : IsClosedImmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbedding R σ hσ) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveBlowup.isClosedImmersion_projMap_of_surjective _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingHom_surjective R σ hσ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.var_mem_linearEmbedding_of_not_mem_range (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.projectiveSpaceOfDim R N) (k : Fin (K + 1)) (hk : k ∉ Set.range σ) :
    (MvPolynomial.X k : MvPolynomial (Fin (K + 1)) R) ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbedding R σ hσ x).asHomogeneousIdeal := by
  show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingHom R σ hσ (MvPolynomial.X k) ∈ x.asHomogeneousIdeal
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingHom_X_of_not_mem_range R σ hσ k hk]
  exact zero_mem _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.away_map_linearEmbeddingHom_baseMap {s : MvPolynomial (Fin (K + 1)) R} (hs : s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.totalDegreeGrading R K 1) (c : R) :
    Away.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingHom R σ hσ) s (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.algebraMapAway R K s c) = _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.algebraMapAway R N (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingHom R σ hσ s) c := by
  have hC : ∀ M : ℕ, (MvPolynomial.C c : MvPolynomial (Fin (M + 1)) R) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.totalDegreeGrading R M 0 := fun M =>
    (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_C _ c)
  have hs' := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingHom R σ hσ).map_mem hs
  have e1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.algebraMapAway R K s c = _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.dehomogenize R K hs (MvPolynomial.C c) := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.dehomogenize]
  have e2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.algebraMapAway R N (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingHom R σ hσ s) c = _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.dehomogenize R N hs' (MvPolynomial.C c) := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.dehomogenize]
  rw [e1, e2, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.dehomogenize_eq_mk R K hs (hC K), _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.dehomogenize_eq_mk R N hs' (hC N), Away.map_mk]
  apply HomogeneousLocalization.val_injective
  simp only [Away.val_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingHom_C]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.awayι_comp_linearEmbedding_comp_toSpec (i : Fin (N + 1)) :
    Proj.awayι (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.totalDegreeGrading R N) (MvPolynomial.X i) (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.X_mem_totalDegreeGrading_one R N i) one_pos ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbedding R σ hσ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.projectiveSpaceOfDim.toSpec R K =
      Proj.awayι (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.totalDegreeGrading R N) (MvPolynomial.X i) (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.X_mem_totalDegreeGrading_one R N i) one_pos ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.projectiveSpaceOfDim.toSpec R N := by
  have key : ∀ (y : MvPolynomial (Fin (N + 1)) R) (hy : y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.totalDegreeGrading R N 1),
      y = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingHom R σ hσ (MvPolynomial.X (σ i)) →
      Proj.awayι (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.totalDegreeGrading R N) y hy one_pos ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbedding R σ hσ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.projectiveSpaceOfDim.toSpec R K =
        Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.algebraMapAway R N y)) := by
    intro y hy e
    subst e
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbedding, Proj.awayι_comp_map_assoc _ _ one_pos _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.X_mem_totalDegreeGrading_one R K (σ i)),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.awayι_comp_toSpec R K (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.X_mem_totalDegreeGrading_one R K (σ i)), ← Spec.map_comp]
    congr 1
    ext c
    exact congrArg HomogeneousLocalization.val (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.away_map_linearEmbeddingHom_baseMap R σ hσ (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.X_mem_totalDegreeGrading_one R K (σ i)) c)
  rw [key _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddingHom_X R σ hσ i).symm, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.awayι_comp_toSpec R N (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.X_mem_totalDegreeGrading_one R N i)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbedding_comp_toSpec : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbedding R σ hσ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.projectiveSpaceOfDim.toSpec R K = _root_.Desingularization.LogResolution.ExistenceOfResolution.projectiveSpaceOfDim.toSpec R N :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.chartOpenCover R N).hom_ext _ _ fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.awayι_comp_linearEmbedding_comp_toSpec R σ hσ i

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.LinearEmbeddings
