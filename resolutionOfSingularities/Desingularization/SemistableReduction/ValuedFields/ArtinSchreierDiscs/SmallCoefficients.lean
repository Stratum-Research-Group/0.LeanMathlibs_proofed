import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.GaussNormEvaluation
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.Rescaling
open Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ArcZeroSet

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

lemma norm_mul_lt_one {f g : PowerSeries Q} (hf : ∀ d, ‖PowerSeries.coeff d f‖ < 1)
    (hg : ∀ d, ‖PowerSeries.coeff d g‖ ≤ 1) (n : ℕ) : ‖PowerSeries.coeff n (f * g)‖ < 1 := by
  rw [PowerSeries.coeff_mul]
  apply norm_sum_lt_one
  intro x _
  rw [norm_mul]
  calc ‖PowerSeries.coeff x.1 f‖ * ‖PowerSeries.coeff x.2 g‖ ≤ ‖PowerSeries.coeff x.1 f‖ * 1 :=
        mul_le_mul_of_nonneg_left (hg _) (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact hf _

lemma coeff_monomial_integral {σ : Type} [Fintype σ] [DecidableEq σ] {l : σ → PowerSeries Q}
    (hl : ∀ s d, ‖PowerSeries.coeff d (l s)‖ ≤ 1) (I : σ →₀ ℕ) (d : ℕ) :
    ‖PowerSeries.coeff d (minOrder l I)‖ ≤ 1 := by
  have := bound_monomial (r := 1) one_pos zero_le_one (X := l) (fun s n => by simpa using hl s n) I d
  simpa using this

theorem coeff_subst_lt_one {σ : Type} [Fintype σ] [DecidableEq σ]
    {l : σ → PowerSeries Q} (hl0 : zeroSet l) (hl : ∀ s d, ‖PowerSeries.coeff d (l s)‖ < 1)
    {G : MvPowerSeries σ Q} (hG : ∀ I, ‖coeff I G‖ ≤ 1) {m : ℕ} (hm : 0 < m) :
    ‖PowerSeries.coeff m (subst l G : PowerSeries Q)‖ < 1 := by
  rw [coeff_subst_eq_finsum hl0 G m (substitution σ m) subset_rfl]
  apply norm_sum_lt_one
  intro I _
  by_cases hI : I = 0
  · subst hI
    rw [monomial_zero, PowerSeries.coeff_one, if_neg hm.ne']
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
    have hmn : minOrder l I = l s * minOrder l (I - Finsupp.single s 1) := by
      conv_lhs => rw [hdec]
      rw [monomial_add, monomial_single, pow_one]
    rw [hmn, norm_mul]
    have h1 := norm_mul_lt_one (hl s) (coeff_monomial_integral (fun s d => (hl s d).le) (I - Finsupp.single s 1)) m
    calc ‖coeff I G‖ * ‖PowerSeries.coeff m (l s * minOrder l (I - Finsupp.single s 1))‖
        ≤ 1 * ‖PowerSeries.coeff m (l s * minOrder l (I - Finsupp.single s 1))‖ :=
          mul_le_mul_of_nonneg_right (hG _) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact h1

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.Rescaling
