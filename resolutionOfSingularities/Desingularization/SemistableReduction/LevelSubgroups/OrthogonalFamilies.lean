import Desingularization.SemistableReduction.LevelSubgroups.FrobeniusDecomposition
open Filter Topology

namespace Desingularization.SemistableReduction.AnalyticFrames.ClosePairExtension

section
variable {E : Type*} [NormedField E] [IsUltrametricDist E] (F : Subfield E)

def IsOrthogonal (θ : ℝ) {m : ℕ} (π : Fin m → E) : Prop :=
  ∀ l : Fin m → E, (∀ k, l k ∈ F) → ∀ k, θ * (‖π k‖ * ‖l k‖) ≤ ‖∑ k, π k * l k‖

lemma IsOrthogonal.mono {θ θ' : ℝ} {m : ℕ} {π : Fin m → E} (h : IsOrthogonal F θ' π) (hθ : θ ≤ θ') :
    IsOrthogonal F θ π :=
  fun l hl k => (mul_le_mul_of_nonneg_right hθ (by positivity)).trans (h l hl k)

lemma exists_eq_sum_mul_of_forall_approx (hF : IsComplete (F : Set E)) {θ : ℝ} (hθ : 0 < θ) {m : ℕ}
    {π : Fin m → E} (ho : IsOrthogonal F θ π) (v : E)
    (hv : ∀ ε > 0, ∃ l : Fin m → E, (∀ k, l k ∈ F) ∧ ‖v - ∑ k, π k * l k‖ < ε) :
    ∃ μ : Fin m → E, (∀ k, μ k ∈ F) ∧ v = ∑ k, π k * μ k := by
  classical
  choose l hlF hl using fun n : ℕ => hv (1 / ((n : ℝ) + 1)) (by positivity)
  set l' : ℕ → Fin m → E := fun n k => if π k = 0 then 0 else l n k with hl'
  have hl'F : ∀ n k, l' n k ∈ F := fun n k => by
    simp only [hl']; split_ifs
    · exact F.zero_mem
    · exact hlF n k
  have hsum : ∀ n, ∑ k, π k * l' n k = ∑ k, π k * l n k := fun n =>
    Finset.sum_congr rfl fun k _ => by
      simp only [hl']; split_ifs with h
      · simp [h]
      · rfl
  have hdiff : ∀ n n' k, θ * (‖π k‖ * ‖l' n k - l' n' k‖) ≤
      max (1 / ((n : ℝ) + 1)) (1 / ((n' : ℝ) + 1)) := by
    intro n n' k
    refine (ho (fun k => l' n k - l' n' k)
      (fun k => F.sub_mem (hl'F n k) (hl'F n' k)) k).trans ?_
    have e : ∑ k, π k * (l' n k - l' n' k) =
        (v - ∑ k, π k * l n' k) - (v - ∑ k, π k * l n k) := by
      simp only [mul_sub, Finset.sum_sub_distrib, hsum]; ring
    rw [e, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    rw [norm_neg, max_comm]; exact max_le_max (hl n).le (hl n').le
  have hcauchy : ∀ k, CauchySeq fun n => l' n k := by
    intro k
    by_cases hk : π k = 0
    · have : (fun n => l' n k) = fun _ => 0 := funext fun n => by simp [hl', hk]
      rw [this]; exact cauchySeq_const 0
    · have hpk : 0 < θ * ‖π k‖ := mul_pos hθ (norm_pos_iff.2 hk)
      refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => 1 / ((N : ℝ) + 1) / (θ * ‖π k‖))
        (fun n n' N hn hn' => ?_) ?_
      · rw [dist_eq_norm, le_div_iff₀ hpk]
        have h1 := hdiff n n' k
        have h2 : max (1 / ((n : ℝ) + 1)) (1 / ((n' : ℝ) + 1)) ≤ 1 / ((N : ℝ) + 1) :=
          max_le
            (one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast Nat.add_le_add_right hn 1))
            (one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast Nat.add_le_add_right hn' 1))
        nlinarith
      · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (θ * ‖π k‖)
  choose μ hμF hμ using fun k =>
    cauchySeq_tendsto_of_isComplete hF (fun n => hl'F n k) (hcauchy k)
  refine ⟨μ, hμF, ?_⟩
  have h1 : Tendsto (fun n => ∑ k, π k * l' n k) atTop (𝓝 (∑ k, π k * μ k)) :=
    tendsto_finsetSum _ fun k _ => (hμ k).const_mul (π k)
  have h2 : Tendsto (fun n => ∑ k, π k * l' n k) atTop (𝓝 v) := by
    simp only [hsum]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [norm_sub_rev]; exact (hl n).le
  exact tendsto_nhds_unique h2 h1

end
end Desingularization.SemistableReduction.AnalyticFrames.ClosePairExtension
