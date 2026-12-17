import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorHulls
open scoped NNReal
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.BoundedSeriesSubalgebra
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma norm_sum_le_of_norm_le {ι : Type*} (s : Finset ι) (f : ι → Q) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC h

lemma norm_sum_lt_of_norm_lt {ι : Type*} (s : Finset ι) (f : ι → Q) {C : ℝ} (hC : 0 < C)
    (h : ∀ i ∈ s, ‖f i‖ < C) : ‖∑ i ∈ s, f i‖ < C := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hC
  exact lt_of_le_of_lt (hs.norm_sum_le_sup'_norm f) ((Finset.sup'_lt_iff hs).2 h)

lemma norm_add_lt_of_norm_lt {a b : Q} {C : ℝ} (ha : ‖a‖ < C) (hb : ‖b‖ < C) : ‖a + b‖ < C :=
  lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max a b) (max_lt ha hb)

lemma norm_add_le_of_norm_le {a b : Q} {C : ℝ} (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C) : ‖a + b‖ ≤ C :=
  le_trans (IsUltrametricDist.norm_add_le_max a b) (max_le ha hb)

lemma norm_sub_le_of_norm_le {a b : Q} {C : ℝ} (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C) : ‖a - b‖ ≤ C := by
  rw [sub_eq_add_neg]
  exact norm_add_le_of_norm_le ha (by rwa [norm_neg])

lemma norm_pow_sub_pow_le {y w : Q} (hy : ‖y‖ ≤ 1) (hw : ‖w‖ ≤ 1) (i : ℕ) :
    ‖y ^ i - w ^ i‖ ≤ ‖y - w‖ := by
  rw [← geom_sum₂_mul, norm_mul]
  have : ‖∑ k ∈ Finset.range i, y ^ k * w ^ (i - 1 - k)‖ ≤ 1 :=
    norm_sum_le_of_norm_le _ _ zero_le_one fun k _ => by
      rw [norm_mul, norm_pow, norm_pow]
      exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hy) (by positivity)
        (pow_le_one₀ (norm_nonneg _) hw)
  calc _ ≤ 1 * ‖y - w‖ := by gcongr
    _ = _ := one_mul _

open Polynomial in
lemma norm_eval_sub_eval_le (F : Q[X]) (hF : ∀ i, ‖F.coeff i‖ ≤ 1) {y w : Q} (hy : ‖y‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖F.eval y - F.eval w‖ ≤ ‖y - w‖ := by
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_norm_le _ _ (norm_nonneg _) fun i _ => ?_
  rw [← mul_sub, norm_mul]
  calc _ ≤ 1 * ‖y - w‖ := by gcongr; exacts [hF i, norm_pow_sub_pow_le hy hw i]
    _ = _ := one_mul _

open Polynomial in
lemma norm_le_one_of_isRoot_monic (F : Q[X]) (hm : F.Monic) (hF : ∀ i, ‖F.coeff i‖ ≤ 1) {z : Q}
    (hz : F.eval z = 0) : ‖z‖ ≤ 1 := by
  by_contra hlt
  push_neg at hlt
  rw [eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul] at hz
  have hS : ‖∑ i ∈ Finset.range F.natDegree, F.coeff i * z ^ i‖ < ‖z ^ F.natDegree‖ := by
    refine norm_sum_lt_of_norm_lt _ _ (by rw [norm_pow]; positivity) fun i hi => ?_
    rw [norm_mul, norm_pow, norm_pow]
    calc ‖F.coeff i‖ * ‖z‖ ^ i ≤ 1 * ‖z‖ ^ i := by gcongr; exact hF i
      _ < ‖z‖ ^ F.natDegree := by
        rw [one_mul]; exact pow_lt_pow_right₀ hlt (Finset.mem_range.1 hi)
  have : ‖z ^ F.natDegree‖ = ‖∑ i ∈ Finset.range F.natDegree, F.coeff i * z ^ i‖ := by
    rw [eq_neg_of_add_eq_zero_right hz, norm_neg]
  linarith

end

section
open Polynomial

lemma homogenize_prod_X_sub_C {R : Type*} [Field R] (s : Multiset R) :
    homogenize ((s.map fun z => Polynomial.X - Polynomial.C z).prod) (Multiset.card s) =
      (s.map fun z => (MvPolynomial.X 0 - MvPolynomial.C z * MvPolynomial.X 1 :
        MvPolynomial (Fin 2) R)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [homogenize_one]
  | cons z t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_comm, homogenize_mul, ih]
    · simp [homogenize_sub, homogenize_X, homogenize_C]
    · exact natDegree_X_sub_C_le z
    · rw [natDegree_multiset_prod_X_sub_C_eq_card]

end
end Desingularization.LogResolution.DeckTransformations.BoundedSeriesSubalgebra
