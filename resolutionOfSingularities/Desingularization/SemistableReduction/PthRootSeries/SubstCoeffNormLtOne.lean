import Desingularization.SemistableReduction.PthRootSeries.OneVariableEvaluation
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ArcTaylorSubstitution
open Desingularization.SemistableReduction.ArtinSchreierDiscs.LineSeriesBound

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma norm_sum_lt_one {ι : Type*} (s : Finset ι) (f : ι → Q) (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma norm_coeff_mul_lt_one {f g : PowerSeries Q} (hf : ∀ d, ‖PowerSeries.coeff d f‖ < 1)
    (hg : ∀ d, ‖PowerSeries.coeff d g‖ ≤ 1) (n : ℕ) : ‖PowerSeries.coeff n (f * g)‖ < 1 := by
  rw [PowerSeries.coeff_mul]
  apply norm_sum_lt_one
  intro x _
  rw [norm_mul]
  calc ‖PowerSeries.coeff x.1 f‖ * ‖PowerSeries.coeff x.2 g‖ ≤ ‖PowerSeries.coeff x.1 f‖ * 1 :=
        mul_le_mul_of_nonneg_left (hg _) (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact hf _

lemma norm_coeff_monomialOfFamily_le_one {σ : Type} [Fintype σ] [DecidableEq σ] {l : σ → PowerSeries Q}
    (hl : ∀ s d, ‖PowerSeries.coeff d (l s)‖ ≤ 1) (I : σ →₀ ℕ) (d : ℕ) :
    ‖PowerSeries.coeff d (monomialOfFamily l I)‖ ≤ 1 := by
  have := weightedCoeffBound_monomialOfFamily (r := 1) one_pos zero_le_one (X := l) (fun s n => by simpa using hl s n) I d
  simpa using this

theorem norm_coeff_subst_lt_one {σ : Type} [Fintype σ] [DecidableEq σ]
    {l : σ → PowerSeries Q} (hl0 : ConstantCoeffsZero l) (hl : ∀ s d, ‖PowerSeries.coeff d (l s)‖ < 1)
    {G : MvPowerSeries σ Q} (hG : ∀ I, ‖coeff I G‖ ≤ 1) {m : ℕ} (hm : 0 < m) :
    ‖PowerSeries.coeff m (subst l G : PowerSeries Q)‖ < 1 := by
  rw [coeff_subst_eq_sum_coeff_mul hl0 G m (multiIndicesDegreeLe σ m) subset_rfl]
  apply norm_sum_lt_one
  intro I _
  by_cases hI : I = 0
  · subst hI
    rw [monomialOfFamily_zero, PowerSeries.coeff_one, if_neg hm.ne']
    simp
  · obtain ⟨s, hs⟩ : ∃ s, I s ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hI (Finsupp.ext h)
    have hdec : I = Finsupp.single s 1 + (I - Finsupp.single s 1) := by
      ext t
      rcases eq_or_ne s t with rfl | h
      · simp; omega
      · simp [h]
    have hmn : monomialOfFamily l I = l s * monomialOfFamily l (I - Finsupp.single s 1) := by
      conv_lhs => rw [hdec]
      rw [monomialOfFamily_add, monomialOfFamily_single, pow_one]
    rw [hmn, norm_mul]
    have h1 := norm_coeff_mul_lt_one (hl s)
      (norm_coeff_monomialOfFamily_le_one (fun s d => (hl s d).le) (I - Finsupp.single s 1)) m
    calc ‖coeff I G‖ * ‖PowerSeries.coeff m (l s * monomialOfFamily l (I - Finsupp.single s 1))‖
        ≤ 1 * ‖PowerSeries.coeff m (l s * monomialOfFamily l (I - Finsupp.single s 1))‖ :=
          mul_le_mul_of_nonneg_right (hG _) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact h1

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.ArcTaylorSubstitution
