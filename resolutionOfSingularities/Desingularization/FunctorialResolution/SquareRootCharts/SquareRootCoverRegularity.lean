import Desingularization.FunctorialResolution.SquareRootCharts.Definitions
import Desingularization.FunctorialResolution.SquareRootCharts.Regularity.ClosedFibre
import Desingularization.FunctorialResolution.SquareRootCharts.Regularity.CoverRelations
import Desingularization.FunctorialResolution.SquareRootCharts.Regularity.DimensionBounds
namespace Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCoverRegularity
universe u

section

open MvPolynomial IsLocalRing

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.isRegularLocalRing_localization_squareRootCover : _root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCoverRegularity.{u} := by
  intro B _ _ _ r l m z hz hdim hσex P _ hP
  obtain ⟨σ, hσinj, hσ⟩ := hσex
  classical
  let g : Fin m → _root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l := fun j =>
    if h : ∃ D, σ D = j then _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.rootVariable l (Classical.choose h).1 else algebraMap B (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l) (z j)
  have hgσ : ∀ D, g (σ D) = _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.rootVariable l D.1 := by
    intro D
    have h : ∃ D', σ D' = σ D := ⟨D, rfl⟩
    simp only [g, dif_pos h]
    rw [hσinj (Classical.choose_spec h)]
  have hgz : ∀ j, (¬ ∃ D, σ D = j) → g j = algebraMap B (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l) (z j) := by
    intro j h
    simp only [g, dif_neg h]
  let s : Finset (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l) := Finset.univ.image g
  have hzm : ∀ j, z j ∈ maximalIdeal B := fun j => hz ▸ Ideal.subset_span ⟨j, rfl⟩
  have hzP : ∀ j, algebraMap B (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l) (z j) ∈ P := by
    intro j
    rw [← Ideal.mem_comap, hP]
    exact hzm j
  have huP : ∀ D : {D : Fin r // ¬ IsUnit (l D)}, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.rootVariable l D.1 ∈ P := by
    intro D
    have h2 : _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.rootVariable l D.1 ^ 2 ∈ P := by
      rw [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.rootVariable_sq_eq, hσ D]
      exact P.mul_mem_left _ (hzP _)
    exact ‹P.IsPrime›.mem_of_pow_mem 2 h2
  have hsP : (s : Set (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l)) ⊆ P := by
    intro x hx
    simp only [s, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
    obtain ⟨j, rfl⟩ := hx
    by_cases h : ∃ D, σ D = j
    · obtain ⟨D, rfl⟩ := h
      rw [hgσ]
      exact huP D
    · rw [hgz j h]
      exact hzP j
  have hsI : Ideal.span (s : Set (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l)) = _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberIdeal l := by
    apply le_antisymm
    · rw [Ideal.span_le]
      intro x hx
      simp only [s, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
      obtain ⟨j, rfl⟩ := hx
      by_cases h : ∃ D, σ D = j
      · obtain ⟨D, rfl⟩ := h
        rw [hgσ]
        exact Ideal.mem_sup_right (Ideal.subset_span ⟨D, rfl⟩)
      · rw [hgz j h]
        exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (hzm j))
    · have hgs : ∀ j, g j ∈ Ideal.span (s : Set (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l)) := fun j =>
        Ideal.subset_span (by simp [s])
      refine sup_le ?_ ?_
      · rw [← hz, Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        by_cases h : ∃ D, σ D = j
        · obtain ⟨D, rfl⟩ := h
          obtain ⟨t, ht⟩ := _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.isUnit_unitVariable l D.1
          have : algebraMap B (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l) (z (σ D)) = ↑t⁻¹ * _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.rootVariable l D.1 ^ 2 := by
            rw [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.rootVariable_sq_eq, ← ht, ← mul_assoc, Units.inv_mul, one_mul, hσ D]
          rw [SetLike.mem_coe, this]
          refine Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ ?_ 2 two_pos)
          rw [← hgσ]
          exact hgs _
        · rw [SetLike.mem_coe, ← hgz j h]
          exact hgs j
      · rw [Ideal.span_le]
        rintro _ ⟨D, rfl⟩
        show _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.rootVariable l D.1 ∈ _
        rw [← hgσ]
        exact hgs _
  haveI hP'p : (P.map (Ideal.Quotient.mk (Ideal.span (s : Set (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l))))).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker, Ideal.span_le]; exact hsP)
  have hP'c : (P.map (Ideal.Quotient.mk (Ideal.span (s : Set (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l))))).comap
      (Ideal.Quotient.mk _) = P := by
    ext x
    rw [Ideal.mem_comap, Ideal.mem_quotient_iff_mem (by rw [Ideal.span_le]; exact hsP)]
  have h1 := _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.spanFinrank_maximalIdeal_le_card_add P s hsP _ hP'c
  haveI : IsRegularRing (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l ⧸ Ideal.span (s : Set (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l))) := by
    haveI := _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.isRegularRing_closedFiber l
    exact IsRegularRing.of_ringEquiv (Ideal.quotEquivOfEq hsI.symm)
  have h2 := (isRegularLocalRing_iff
    (Localization.AtPrime (P.map (Ideal.Quotient.mk (Ideal.span (s : Set (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l))))))).mp
    inferInstance
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height
    (P.map (Ideal.Quotient.mk (Ideal.span (s : Set (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l))))) (Localization.AtPrime _)] at h2
  have hJ : (maximalIdeal B).map (algebraMap B (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l)) ≤ Ideal.span (s : Set (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l)) :=
    hsI ▸ le_sup_left
  have h3 := _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.height_map_quotient_le_of_le (P := P) hJ (by rw [Ideal.span_le]; exact hsP)
  haveI : Module.Flat B (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l) := _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootCover_flat l
  haveI : P.LiesOver (maximalIdeal B) := ⟨hP.symm⟩
  have h4 := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal B) P
  have h5 : (maximalIdeal B).height = m := by
    have := maximalIdeal_height_eq_ringKrullDim (R := B)
    rw [hdim] at this
    exact_mod_cast this
  have hcard : s.card ≤ m := by
    simpa [s] using (Finset.card_image_le (s := Finset.univ) (f := g))
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P]
  exact _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.natCast_le_of_dimension_bounds h1 hcard h2 h3 h4 h5
end

end Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCoverRegularity
