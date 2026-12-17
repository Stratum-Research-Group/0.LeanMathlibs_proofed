import Desingularization.SemistableReduction.TaylorPolydiscs.TateExpansionHullDefs
universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.PolynomialDivisionEstimates

open MvPolynomial

theorem norm_eq_of_norm_sub_lt {F : Type*} [NormedAddCommGroup F] [IsUltrametricDist F] {a b : F}
    (h : ‖a - b‖ < ‖a‖) : ‖b‖ = ‖a‖ := by
  have h1 : ‖b‖ ≤ max ‖a‖ ‖a - b‖ := by
    have := IsUltrametricDist.norm_add_le_max a (-(a - b)); simpa [norm_sub_rev] using this
  have h2 : ‖a‖ ≤ max ‖b‖ ‖a - b‖ := by
    have := IsUltrametricDist.norm_add_le_max b (a - b); simpa using this
  rcases le_total ‖b‖ ‖a - b‖ with hb | hb
  · rw [max_eq_right hb] at h2; exact absurd h2 (not_le.2 h)
  · rw [max_eq_left hb] at h2
    rw [max_eq_left h.le] at h1
    exact le_antisymm h1 h2

section
variable {P E : Type u} [NormedField P] [NormedField E] [IsUltrametricDist E]
  [NormedAlgebra P E] {m : ℕ} {y : Fin m → E}

theorem exists_norm_aeval_le_norm_coeff (hy : ∀ a, ‖y a‖ ≤ 1) (G : MvPolynomial (Fin m) P) :
    ∃ I, ‖aeval y G‖ ≤ ‖G.coeff I‖ := by
  rw [aeval_def, eval₂_eq]
  obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le G.support
    (fun d => algebraMap P E (G.coeff d) * ∏ i ∈ d.support, y i ^ d i)
  refine ⟨i, hi.trans ?_⟩
  rw [norm_mul, norm_algebraMap']
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hy j)

theorem norm_aeval_le_of_norm_coeff_le (hy : ∀ a, ‖y a‖ ≤ 1) (G : MvPolynomial (Fin m) P) {t : ℝ}
    (h : ∀ I, ‖G.coeff I‖ ≤ t) : ‖aeval y G‖ ≤ t := by
  obtain ⟨I, hI⟩ := exists_norm_aeval_le_norm_coeff hy G; exact hI.trans (h I)

theorem norm_aeval_lt_of_norm_coeff_lt (hy : ∀ a, ‖y a‖ ≤ 1) (G : MvPolynomial (Fin m) P) {t : ℝ}
    (h : ∀ I, ‖G.coeff I‖ < t) : ‖aeval y G‖ < t := by
  obtain ⟨I, hI⟩ := exists_norm_aeval_le_norm_coeff hy G; exact hI.trans_lt (h I)

theorem aeval_mem_of_forall_mem {R : Subalgebra P E} (hyR : ∀ a, y a ∈ R) (G : MvPolynomial (Fin m) P) :
    aeval y G ∈ R := by
  have : aeval y G ∈ Algebra.adjoin P (Set.range y) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨G, rfl⟩
  exact Algebra.adjoin_le (Set.range_subset_iff.2 hyR) this

theorem exists_norm_sub_aeval_div_lt_of_mem_closure {x : E}
    (hx : x ∈ closure (IntermediateField.adjoin P (Set.range y) : Set E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : MvPolynomial (Fin m) P, aeval y b ≠ 0 ∧ ‖x - aeval y a / aeval y b‖ < ε := by
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.1 hx ε hε
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨a, rfl⟩ := (AlgHom.mem_range _).1 hr
  obtain ⟨b, rfl⟩ := (AlgHom.mem_range _).1 hs
  by_cases hb : aeval y b = 0
  · refine ⟨0, 1, by simp, ?_⟩
    simpa [hb, dist_eq_norm] using hd
  · exact ⟨a, b, hb, by simpa [dist_eq_norm] using hd⟩

end
end Desingularization.SemistableReduction.UniversalPolydiscs.PolynomialDivisionEstimates
