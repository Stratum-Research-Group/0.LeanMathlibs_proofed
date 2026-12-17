import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.FibreIdeals
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.ShearSubstitutions
import Desingularization.FunctorialResolution.SquareRootCharts.Regularity.DimensionBounds
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRegularity
universe u

section

open MvPolynomial IsLocalRing

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.isRegularLocalRing_localization_vertexRing : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRingRegularity.{u} := by
  intro C _ _ _ r l m z hz hdim hσex Sset P _ hP
  obtain ⟨σ, hσinj, hσ⟩ := hσex
  classical
  let R := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l Sset
  let N : Finset (Fin r) := Finset.univ.filter fun D => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexX l Sset D ∈ P
  let g : Fin m → R := fun j =>
    if h : ∃ D, σ D = j ∧ D.1 ∈ Sset then _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexGenerator l Sset N (Classical.choose h).1
    else algebraMap C R (z j)
  have hgσ : ∀ D, D.1 ∈ Sset → g (σ D) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexGenerator l Sset N D.1 := by
    intro D hD
    have h : ∃ D', σ D' = σ D ∧ D'.1 ∈ Sset := ⟨D, rfl, hD⟩
    simp only [g, dif_pos h]
    rw [hσinj (Classical.choose_spec h).1]
  have hgz : ∀ j, (¬ ∃ D, σ D = j ∧ D.1 ∈ Sset) → g j = algebraMap C R (z j) := by
    intro j h
    simp only [g, dif_neg h]
  let s : Finset R := Finset.univ.image g
  have hzm : ∀ j, z j ∈ maximalIdeal C := fun j => hz ▸ Ideal.subset_span ⟨j, rfl⟩
  have hmP : ∀ c ∈ maximalIdeal C, algebraMap C R c ∈ P := by
    intro c hc
    rw [← Ideal.mem_comap, hP]
    exact hc
  have hgRP : ∀ D : Fin r, D ∈ Sset → ¬ IsUnit (l D) → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexGenerator l Sset N D ∈ P := by
    intro D hS hu
    unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexGenerator
    split_ifs with hN
    · exact (Finset.mem_filter.mp hN).2
    · have hx : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexX l Sset D ∉ P := fun hx => hN (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
      have h2 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexX l Sset D ^ 2 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexY l Sset D ∈ P := by
        rw [← _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.algebraMap_eq_vertexX_sq_mul_vertexY l Sset hS]
        exact hmP _ ((mem_maximalIdeal _).mpr hu)
      rcases ‹P.IsPrime›.mem_or_mem h2 with h3 | h3
      · exact absurd (‹P.IsPrime›.mem_of_pow_mem 2 h3) hx
      · exact h3
  have hsP : (s : Set R) ⊆ P := by
    intro x hx
    simp only [s, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
    obtain ⟨j, rfl⟩ := hx
    by_cases h : ∃ D, σ D = j ∧ D.1 ∈ Sset
    · obtain ⟨D, rfl, hD⟩ := h
      rw [hgσ D hD]
      exact hgRP D.1 hD D.2
    · rw [hgz j h]
      exact hmP _ (hzm j)
  have hgs : ∀ j, g j ∈ Ideal.span (s : Set R) := fun j => Ideal.subset_span (by simp [s])
  have hsI : Ideal.span (s : Set R) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.fiberIdeal l Sset N := by
    apply le_antisymm
    · rw [Ideal.span_le]
      intro x hx
      simp only [s, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
      obtain ⟨j, rfl⟩ := hx
      by_cases h : ∃ D, σ D = j ∧ D.1 ∈ Sset
      · obtain ⟨D, rfl, hD⟩ := h
        rw [hgσ D hD]
        exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexGenerator_mem_fiberIdeal l Sset N D.1 ⟨hD, D.2⟩
      · rw [hgz j h]
        exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (hzm j))
    · refine sup_le ?_ ?_
      · rw [← hz, Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        by_cases h : ∃ D, σ D = j ∧ D.1 ∈ Sset
        · obtain ⟨D, rfl, hD⟩ := h
          obtain ⟨u, hu⟩ := hσ D
          have hl : algebraMap C R (l D.1) ∈ Ideal.span (s : Set R) := by
            rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.algebraMap_eq_vertexX_sq_mul_vertexY l Sset hD]
            have hg := hgs (σ D)
            rw [hgσ D hD] at hg
            unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexGenerator at hg
            split_ifs at hg
            · have : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexX l Sset D.1 ^ 2 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexY l Sset D.1 =
                  _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexX l Sset D.1 * (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexX l Sset D.1 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexY l Sset D.1) := by
                ring
              rw [this]
              exact Ideal.mul_mem_right _ _ hg
            · exact Ideal.mul_mem_left _ _ hg
          rw [SetLike.mem_coe, ← hu, map_mul]
          exact Ideal.mul_mem_right _ _ hl
        · rw [SetLike.mem_coe, ← hgz j h]
          exact hgs j
      · rw [Ideal.span_le]
        rintro _ ⟨⟨D, hS, hu⟩, rfl⟩
        show _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexGenerator l Sset N D ∈ _
        rw [← hgσ ⟨D, hu⟩ hS]
        exact hgs _
  haveI hP'p : (P.map (Ideal.Quotient.mk (Ideal.span (s : Set R)))).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker, Ideal.span_le]; exact hsP)
  have hP'c : (P.map (Ideal.Quotient.mk (Ideal.span (s : Set R)))).comap
      (Ideal.Quotient.mk _) = P := by
    ext x
    rw [Ideal.mem_comap, Ideal.mem_quotient_iff_mem (by rw [Ideal.span_le]; exact hsP)]
  have h1 := _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.spanFinrank_maximalIdeal_le_card_add P s hsP _ hP'c
  haveI : IsRegularRing (R ⧸ Ideal.span (s : Set R)) := by
    haveI := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.isRegularRing_vertexFiber l Sset N
    exact IsRegularRing.of_ringEquiv (Ideal.quotEquivOfEq hsI.symm)
  have h2 := (isRegularLocalRing_iff
    (Localization.AtPrime (P.map (Ideal.Quotient.mk (Ideal.span (s : Set R)))))).mp
    inferInstance
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height
    (P.map (Ideal.Quotient.mk (Ideal.span (s : Set R)))) (Localization.AtPrime _)] at h2
  have hJ : (maximalIdeal C).map (algebraMap C R) ≤ Ideal.span (s : Set R) :=
    hsI ▸ le_sup_left
  have h3 := _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.height_map_quotient_le_of_le (P := P) hJ (by rw [Ideal.span_le]; exact hsP)
  haveI : Module.Flat C R := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexRing_flat l Sset
  haveI : P.LiesOver (maximalIdeal C) := ⟨hP.symm⟩
  have h4 := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal C) P
  have h5 : (maximalIdeal C).height = m := by
    have := maximalIdeal_height_eq_ringKrullDim (R := C)
    rw [hdim] at this
    exact_mod_cast this
  have hcard : s.card ≤ m := by
    simpa [s] using (Finset.card_image_le (s := Finset.univ) (f := g))
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P]
  exact _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.natCast_le_of_dimension_bounds h1 hcard h2 h3 h4 h5

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRegularity
