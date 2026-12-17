import Desingularization.AlgebraicIndependence.RegularLocalRingQuotient
import Desingularization.LogResolution.MonomialFactorization.MonomialFactorization
import Mathlib
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.RegularParameterQuotients
universe u

section

open IsLocalRing

section
variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isRegularLocalRing_of_parameters {d : ℕ} (y : Fin d → A) (hspan : Ideal.span (Set.range y) = maximalIdeal A)
    (hdim : ringKrullDim A = d) : IsRegularLocalRing A := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [← hspan, hdim]
  have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := A) (Set.finite_range y)
  have h2 : (Set.range y).ncard ≤ d := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by simp)
  exact_mod_cast h1.trans h2

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.parameter_notMem_span_parameter {d : ℕ} (y : Fin d → A) (hspan : Ideal.span (Set.range y) = maximalIdeal A)
    (hdim : ringKrullDim A = d) {j₁ j₂ : Fin d} (hne : j₁ ≠ j₂) : y j₂ ∉ Ideal.span {y j₁} := by
  classical
  intro hmem
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hmem
  set S : Finset A := (Finset.univ.erase j₂).image y
  have hS : Ideal.span (S : Set A) = maximalIdeal A := by
    apply le_antisymm
    · rw [← hspan]
      apply Ideal.span_mono
      intro x hx
      simp only [S, Finset.coe_image, Set.mem_image] at hx
      obtain ⟨j, -, rfl⟩ := hx
      exact ⟨j, rfl⟩
    · rw [← hspan, Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hj : j = j₂
      · subst hj
        rw [← ha]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by
          simp only [S, Finset.coe_image, Set.mem_image, Finset.coe_erase]
          exact ⟨j₁, ⟨Finset.mem_coe.mpr (Finset.mem_univ _), hne⟩, rfl⟩))
      · exact Ideal.subset_span (by
          simp only [S, Finset.coe_image, Set.mem_image, Finset.coe_erase]
          exact ⟨j, ⟨Finset.mem_coe.mpr (Finset.mem_univ _), hj⟩, rfl⟩)
  have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := A) S.finite_toSet
  rw [show Submodule.span A (S : Set A) = maximalIdeal A from hS, Set.ncard_coe_finset] at h1
  have h2 : S.card ≤ d - 1 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have h3 := ringKrullDim_le_spanFinrank_maximalIdeal (R := A)
  rw [hdim] at h3
  have h4 : (d : WithBot ℕ∞) ≤ ((d - 1 : ℕ) : WithBot ℕ∞) :=
    h3.trans (by exact_mod_cast h1.trans h2)
  have h5 : d ≤ d - 1 := by exact_mod_cast h4
  have : 0 < d := Fin.pos j₁
  omega

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.parameter_ne_zero {d : ℕ} (y : Fin d → A) (hspan : Ideal.span (Set.range y) = maximalIdeal A)
    (hdim : ringKrullDim A = d) (j₂ : Fin d) : y j₂ ≠ 0 := by
  classical
  intro h0
  set S : Finset A := (Finset.univ.erase j₂).image y
  have hS : Ideal.span (S : Set A) = maximalIdeal A := by
    apply le_antisymm
    · rw [← hspan]
      apply Ideal.span_mono
      intro x hx
      simp only [S, Finset.coe_image, Set.mem_image] at hx
      obtain ⟨j, -, rfl⟩ := hx
      exact ⟨j, rfl⟩
    · rw [← hspan, Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hj : j = j₂
      · subst hj
        rw [h0]
        exact Ideal.zero_mem _
      · exact Ideal.subset_span (by
          simp only [S, Finset.coe_image, Set.mem_image, Finset.coe_erase]
          exact ⟨j, ⟨Finset.mem_coe.mpr (Finset.mem_univ _), hj⟩, rfl⟩)
  have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := A) S.finite_toSet
  rw [show Submodule.span A (S : Set A) = maximalIdeal A from hS, Set.ncard_coe_finset] at h1
  have h2 : S.card ≤ d - 1 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have h3 := ringKrullDim_le_spanFinrank_maximalIdeal (R := A)
  rw [hdim] at h3
  have h4 : (d : WithBot ℕ∞) ≤ ((d - 1 : ℕ) : WithBot ℕ∞) :=
    h3.trans (by exact_mod_cast h1.trans h2)
  have h5 : d ≤ d - 1 := by exact_mod_cast h4
  have : 0 < d := Fin.pos j₂
  omega

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.span_parameter_isPrime {d : ℕ} (y : Fin d → A) (hspan : Ideal.span (Set.range y) = maximalIdeal A)
    (hdim : ringKrullDim A = d) (j : Fin d) : (Ideal.span {y j}).IsPrime := by
  have := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isRegularLocalRing_of_parameters y hspan hdim
  have hym : ∀ i, y i ∈ maximalIdeal A := fun i => hspan ▸ Ideal.subset_span ⟨i, rfl⟩
  exact _root_.Desingularization.LocalCoordinates.RegularAndNormalCrossings.RegularLocalRing.isPrime_span_singleton y hym (_root_.Desingularization.LogResolution.RegularSystemMonomials.linearIndependent_toCotangent_of_span_eq_maximalIdeal y hspan hdim hym) j

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.RegularParameterQuotients
