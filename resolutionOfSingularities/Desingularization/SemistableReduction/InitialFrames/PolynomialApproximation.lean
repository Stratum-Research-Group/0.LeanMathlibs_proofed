import Desingularization.SemistableReduction.InitialFrames.ClosedRelationIdeal
open MvPowerSeries Filter Topology

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.FrameExtension
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AffinoidFrames.FrobeniusSpan Desingularization.PolydiscAutomorphisms.SubstitutionInverse Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
  {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {ι : F →+* P} {M : ℕ} {x' : Fin M → P}

set_option maxHeartbeats 1600000 in
lemma exists_polynomial_near_of_mem_span_polynomialRelations (j : TateAlgebra (Fin M) F) (hj : j ∈ Ideal.span (polynomialRelations ι x')) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : MvPolynomial (Fin M) F, MvPolynomial.eval₂ ι x' A = 0 ∧ ‖j - ofPolynomial A‖ < δ := by
  induction hj using Submodule.span_induction generalizing δ with
  | mem a ha =>
    obtain ⟨A, hA, rfl⟩ := ha
    exact ⟨A, hA, by simpa using hδ⟩
  | zero => exact ⟨0, by simp, by simpa using hδ⟩
  | add a b _ _ iha ihb =>
    obtain ⟨A, hA, hA'⟩ := iha hδ
    obtain ⟨B, hB, hB'⟩ := ihb hδ
    refine ⟨A + B, by rw [MvPolynomial.eval₂_add, hA, hB, add_zero], ?_⟩
    rw [map_add, add_sub_add_comm]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hA' hB')
  | smul e a _ iha =>
    obtain ⟨A, hA, hA'⟩ := iha (δ := δ / (‖e‖ + 1)) (by positivity)
    obtain ⟨E, hE⟩ := exists_ofPolynomial_near e (ε := δ / (2 * (‖ofPolynomial A‖ + 1))) (by positivity)
    refine ⟨E * A, by rw [MvPolynomial.eval₂_mul, hA, mul_zero], ?_⟩
    rw [smul_eq_mul, map_mul,
      show e * a - ofPolynomial E * ofPolynomial A = e * (a - ofPolynomial A) + (e - ofPolynomial E) * ofPolynomial A by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · calc ‖e * (a - ofPolynomial A)‖ ≤ ‖e‖ * ‖a - ofPolynomial A‖ := norm_mul_le _ _
        _ ≤ ‖e‖ * (δ / (‖e‖ + 1)) := by gcongr
        _ < δ := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg e]
    · calc ‖(e - ofPolynomial E) * ofPolynomial A‖ ≤ ‖e - ofPolynomial E‖ * ‖ofPolynomial A‖ := norm_mul_le _ _
        _ ≤ δ / (2 * (‖ofPolynomial A‖ + 1)) * ‖ofPolynomial A‖ := by gcongr
        _ < δ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg (ofPolynomial A)]

set_option maxHeartbeats 1600000 in
lemma exists_polynomial_near_of_mem_closedRelationIdeal (j : TateAlgebra (Fin M) F) (hj : j ∈ closedRelationIdeal ι x') {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : MvPolynomial (Fin M) F, MvPolynomial.eval₂ ι x' A = 0 ∧ ‖j - ofPolynomial A‖ < δ := by
  have hj' : j ∈ closure (Ideal.span (polynomialRelations ι x') : Set (TateAlgebra (Fin M) F)) := by
    rw [← Ideal.coe_closure]; exact hj
  obtain ⟨j', hj'm, hd⟩ := Metric.mem_closure_iff.1 hj' δ hδ
  obtain ⟨A, hA, hA'⟩ := exists_polynomial_near_of_mem_span_polynomialRelations j' hj'm hδ
  refine ⟨A, hA, ?_⟩
  rw [show j - ofPolynomial A = (j - j') + (j' - ofPolynomial A) by ring]
  rw [dist_eq_norm] at hd
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hd hA')

lemma norm_eq_of_norm_sub_lt {G : Type*} [SeminormedAddCommGroup G] [IsUltrametricDist G] {a b : G}
    (h : ‖a - b‖ < ‖a‖) : ‖b‖ = ‖a‖ := by
  have h1 : ‖b‖ ≤ max ‖a‖ ‖b - a‖ := by
    have := IsUltrametricDist.norm_add_le_max a (b - a); rwa [add_sub_cancel] at this
  have h2 : ‖a‖ ≤ max ‖b‖ ‖a - b‖ := by
    have := IsUltrametricDist.norm_add_le_max b (a - b); rwa [add_sub_cancel] at this
  rw [norm_sub_rev] at h1
  rcases le_total ‖a‖ ‖a - b‖ with h3 | h3
  · linarith
  rw [max_eq_left h3] at h1
  rcases le_total ‖b‖ ‖a - b‖ with h4 | h4
  · rw [max_eq_right h4] at h2; linarith
  · rw [max_eq_left h4] at h2; linarith

lemma norm_sum_lt_one {G : Type*} [SeminormedAddCommGroup G] [IsUltrametricDist G] {t : ℕ}
    (f : Fin t → G) (h : ∀ l, ‖f l‖ < 1) : ‖∑ l, f l‖ < 1 := by
  obtain ⟨e, he0, he1, hle⟩ := exists_bound_lt_one_of_forall_lt_one_fin (fun l => ‖f l‖) h
  exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg he0 fun l _ => hle l).trans_lt he1

end
end Desingularization.SemistableReduction.AffinoidFrames.FrameExtension
