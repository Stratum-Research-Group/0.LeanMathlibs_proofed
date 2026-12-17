import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.IsometryCoefficients
open scoped Topology
open Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GaussNormEstimates
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

lemma binomial_double {R : Type*} [CommRing R] (d : ℕ → R) (t t'' : R) {F L M1 : ℕ} (hL : F < L)
    (hM : F < M1) :
    ∑ q ∈ (Finset.range L ×ˢ Finset.range M1) with q.1 + q.2 ≤ F,
      ((q.1 + q.2).choose q.1 : R) * d (q.1 + q.2) * t ^ q.1 * t'' ^ q.2 =
    ∑ n ∈ Finset.range (F + 1), d n * (t + t'') ^ n := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun q : ℕ × ℕ => q.1 + q.2)
    (t := Finset.range (F + 1))
    (fun q hq => by simp only [Finset.mem_filter] at hq; exact Finset.mem_range.2 (by omega))]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' := Finset.mem_range.1 hn
  have e : {q ∈ {q ∈ Finset.range L ×ˢ Finset.range M1 | q.1 + q.2 ≤ F} | q.1 + q.2 = n} =
      Finset.HasAntidiagonal.antidiagonal n := by
    ext ⟨l, m⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.HasAntidiagonal.mem_antidiagonal]
    omega
  rw [e, (Commute.all t t'').add_pow' n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  rw [hq, nsmul_eq_mul]
  ring

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma close_trans {a b c : P} (h1 : ‖a - b‖ < 1) (h2 : ‖b - c‖ < 1) : ‖a - c‖ < 1 := by
  have h : a - c = (a - b) + (b - c) := by ring
  rw [h]
  exact norm_add_lt h1 h2

lemma close_sum {ι : Type*} (s : Finset ι) (f g : ι → P) (h : ∀ i ∈ s, ‖f i - g i‖ < 1) :
    ‖∑ i ∈ s, f i - ∑ i ∈ s, g i‖ < 1 := by
  rw [← Finset.sum_sub_distrib]
  exact norm_sum_lt _ _ one_pos h

lemma close_mul_right {a b c : P} (h : ‖a - b‖ < 1) (hc : ‖c‖ ≤ 1) : ‖a * c - b * c‖ < 1 := by
  rw [← sub_mul, norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hc) h

lemma norm_pow_le_one {t : P} (ht : ‖t‖ ≤ 1) (n : ℕ) : ‖t ^ n‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) ht

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GaussNormEstimates
