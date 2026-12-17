import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.NewtonLimit
open Filter Polynomial
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PolynomialFactorizationApproximation

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
variable (ι : P →+* Q)

def associatedPolynomial (T : Q) : Prop := ∀ c : P, ‖c‖ ≤ 1 → ‖T - ι c‖ = 1

noncomputable def generator (W : P[X]) : ℝ :=
  (Finset.range (W.natDegree + 1)).sup' (by simp) fun n => ‖W.coeff n‖

lemma le_gaussNorm (W : P[X]) (n : ℕ) : ‖W.coeff n‖ ≤ generator W := by
  by_cases hn : n ≤ W.natDegree
  · exact Finset.le_sup' (fun n => ‖W.coeff n‖) (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hn), norm_zero]
    exact (norm_nonneg _).trans
      (Finset.le_sup' (fun n => ‖W.coeff n‖) (Finset.mem_range.2 (Nat.succ_pos _)))

lemma gaussNorm_nonneg (W : P[X]) : 0 ≤ generator W := (norm_nonneg _).trans (le_gaussNorm W 0)

lemma exists_gaussNorm_eq (W : P[X]) : ∃ n, ‖W.coeff n‖ = generator W := by
  obtain ⟨n, _, hn⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (W.natDegree + 1)) (by simp)
    fun n => ‖W.coeff n‖
  exact ⟨n, hn.symm⟩

lemma gaussNorm_le {W : P[X]} {B : ℝ} (h : ∀ n, ‖W.coeff n‖ ≤ B) : generator W ≤ B := by
  obtain ⟨n, hn⟩ := exists_gaussNorm_eq W
  rw [← hn]
  exact h n

variable {ι}

lemma norm_eval₂_le (hι : ∀ x, ‖ι x‖ = ‖x‖) (W : P[X]) {t : Q} {R : ℝ} (hR : 1 ≤ R) (ht : ‖t‖ ≤ R) :
    ‖W.eval₂ ι t‖ ≤ R ^ W.natDegree * generator W := by
  rw [eval₂_eq_sum_range]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (pow_nonneg (zero_le_one.trans hR) _) (gaussNorm_nonneg W))
  intro n hn
  rw [norm_mul, hι, norm_pow, mul_comm]
  have hn' : n ≤ W.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
  exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) ht n).trans (pow_le_pow_right₀ hR hn'))
    (le_gaussNorm W n) (norm_nonneg _) (pow_nonneg (zero_le_one.trans hR) _)

lemma gaussNorm_le_norm_eval₂ [IsAlgClosed P] (hι : ∀ x, ‖ι x‖ = ‖x‖) {t : Q} {s : ℝ} (hs : 0 < s)
    (W : P[X]) (hW : ∀ z ∈ W.roots, s * max 1 ‖z‖ ≤ ‖t - ι z‖) :
    generator W * s ^ W.natDegree ≤ ‖W.eval₂ ι t‖ := by
  obtain ⟨n, hn⟩ := exists_gaussNorm_eq W
  rw [← hn]
  exact norm_coeff_le_norm_eval₂ ι hs W hW hι n

lemma associatedPolynomial.norm_sub_eq (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : associatedPolynomial ι T) (z : P) :
    ‖T - ι z‖ = max 1 ‖z‖ := by
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · rw [hT z hz, max_eq_left hz]
  · have h1 : ‖T‖ = 1 := by simpa using hT 0 (by simp)
    rw [max_eq_right hz.le, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by rw [norm_neg, hι, h1]; exact hz.ne), norm_neg, hι, h1, max_eq_right hz.le]

lemma associatedPolynomial.norm_le_one (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : associatedPolynomial ι T) : ‖T‖ ≤ 1 := by
  simpa using (hT.norm_sub_eq hι 0).le

lemma associatedPolynomial.eval₂_eq [IsAlgClosed P] (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : associatedPolynomial ι T) (W : P[X]) :
    ‖W.eval₂ ι T‖ = generator W := by
  refine le_antisymm ?_ ?_
  · simpa using norm_eval₂_le hι W le_rfl (hT.norm_le_one hι)
  · simpa using gaussNorm_le_norm_eval₂ hι one_pos W fun z _ => by rw [one_mul, hT.norm_sub_eq hι]

lemma gaussNorm_eq_zero {W : P[X]} (h : generator W = 0) : W = 0 := by
  ext n
  rw [coeff_zero, ← norm_le_zero_iff, ← h]
  exact le_gaussNorm W n

lemma associatedPolynomial.eval₂_ne_zero [IsAlgClosed P] (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : associatedPolynomial ι T) {W : P[X]}
    (hW : W ≠ 0) : W.eval₂ ι T ≠ 0 := by
  intro h0
  apply hW
  apply gaussNorm_eq_zero
  rw [← hT.eval₂_eq hι, h0, norm_zero]

lemma associatedPolynomial.exists_translate_eval₂_ne_zero (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : associatedPolynomial ι T) {c π : P} (hc : ‖c‖ ≤ 1)
    (hπ0 : π ≠ 0) (hπ1 : ‖π‖ ≤ 1) (z : P) :
    ‖π‖ * max 1 ‖z‖ ≤ ‖(ι c + ι π * T) - ι z‖ ∧ ‖z - c‖ ≤ ‖(ι c + ι π * T) - ι z‖ := by
  have e : (ι c + ι π * T) - ι z = ι π * (T - ι ((z - c) / π)) := by
    rw [map_div₀, map_sub, mul_sub, mul_div_cancel₀ _ ((map_ne_zero ι).2 hπ0)]
    ring
  have hπp : 0 < ‖π‖ := norm_pos_iff.2 hπ0
  have key : ‖(ι c + ι π * T) - ι z‖ = ‖π‖ * max 1 (‖z - c‖ / ‖π‖) := by
    rw [e, norm_mul, hι, hT.norm_sub_eq hι, norm_div]
  rw [key]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hπp.le
    rcases le_or_gt ‖z‖ 1 with hz | hz
    · rw [max_eq_left hz]
      exact le_max_left _ _
    · have hzc : ‖z - c‖ = ‖z‖ := by
        rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
          (by rw [norm_neg]; exact (hc.trans_lt hz).ne'), norm_neg, max_eq_left (hc.trans hz.le)]
      rw [max_eq_right hz.le, hzc]
      refine le_max_of_le_right ((le_div_iff₀ hπp).2 ?_)
      exact mul_le_of_le_one_right (norm_nonneg _) hπ1
  · rw [mul_max_of_nonneg _ _ hπp.le, mul_one, mul_div_cancel₀ _ hπp.ne']
    exact le_max_right _ _

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PolynomialFactorizationApproximation
