import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.RelationIdealOfRestrictedSeries
open MvPowerSeries Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RelationIdeals
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedEvaluation Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedSeriesAlgebra Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
  {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {ι : F →+* P} {M : ℕ} {x' : Fin M → P}

set_option maxHeartbeats 1600000 in
lemma exists_approx_mem_span (j : TateCarrier (Fin M) F) (hj : j ∈ Ideal.span (relationPolynomial ι x')) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : MvPolynomial (Fin M) F, MvPolynomial.eval₂ ι x' A = 0 ∧ ‖j - tatePolynomial A‖ < δ := by
  induction hj using Submodule.span_induction generalizing δ with
  | mem a ha =>
    obtain ⟨A, hA, rfl⟩ := ha
    exact ⟨A, hA, by simpa using hδ⟩
  | zero => exact ⟨0, by simp, by simpa using hδ⟩
  | add a b _ _ iha ihb =>
    obtain ⟨A, hA, hA'⟩ := iha hδ
    obtain ⟨B, hB, hB'⟩ := ihb hδ
    refine ⟨A + B, by rw [MvPolynomial.eval₂_add, hA, hB, add_zero], ?_⟩
    rw [_root_.map_add, add_sub_add_comm]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hA' hB')
  | smul e a _ iha =>
    obtain ⟨A, hA, hA'⟩ := iha (δ := δ / (‖e‖ + 1)) (by positivity)
    obtain ⟨E, hE⟩ := exists_polynomial_near e (ε := δ / (2 * (‖tatePolynomial A‖ + 1))) (by positivity)
    refine ⟨E * A, by rw [MvPolynomial.eval₂_mul, hA, mul_zero], ?_⟩
    rw [smul_eq_mul, _root_.map_mul, show e * a - tatePolynomial E * tatePolynomial A = e * (a - tatePolynomial A) + (e - tatePolynomial E) * tatePolynomial A by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · calc ‖e * (a - tatePolynomial A)‖ ≤ ‖e‖ * ‖a - tatePolynomial A‖ := norm_mul_le _ _
        _ ≤ ‖e‖ * (δ / (‖e‖ + 1)) := by gcongr
        _ < δ := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg e]
    · calc ‖(e - tatePolynomial E) * tatePolynomial A‖ ≤ ‖e - tatePolynomial E‖ * ‖tatePolynomial A‖ := norm_mul_le _ _
        _ ≤ δ / (2 * (‖tatePolynomial A‖ + 1)) * ‖tatePolynomial A‖ := by gcongr
        _ < δ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg (tatePolynomial A)]

set_option maxHeartbeats 1600000 in
lemma approx_relations (j : TateCarrier (Fin M) F) (hj : j ∈ relationIdeal ι x') {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : MvPolynomial (Fin M) F, MvPolynomial.eval₂ ι x' A = 0 ∧ ‖j - tatePolynomial A‖ < δ := by
  have hj' : j ∈ closure (Ideal.span (relationPolynomial ι x') : Set (TateCarrier (Fin M) F)) := by
    rw [← Ideal.coe_closure]; exact hj
  obtain ⟨j', hj'm, hd⟩ := Metric.mem_closure_iff.1 hj' δ hδ
  obtain ⟨A, hA, hA'⟩ := exists_approx_mem_span j' hj'm hδ
  refine ⟨A, hA, ?_⟩
  rw [show j - tatePolynomial A = (j - j') + (j' - tatePolynomial A) by ring]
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
  obtain ⟨e, he0, he1, hle⟩ := exists_max_of_finite (fun l => ‖f l‖) h
  exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg he0 fun l _ => hle l).trans_lt he1

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RelationIdeals
