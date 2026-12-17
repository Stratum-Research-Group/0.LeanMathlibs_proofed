import Mathlib
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.IndexDecrease
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkingSubdivision
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ChartCombinations
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.IntPartialSums
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.PartialSumRealization

open Classical

namespace Desingularization.SemistableReduction.RationalConeComplexes

theorem tightSimplexPartialSumsStepOfEq_of_midpointQuadraticDecrease (h20 : NotTightOfSmallerCombination) (hMidpointQuadraticDecrease : MidpointQuadraticDecrease) (hChartCoeffsOfCombination : ChartCoeffsOfCombination) : TightSimplexPartialSumsStepOfEq := by
  intro n r D hD i ρ R hch S hT p hp p' hp' hx
  obtain ⟨hinj, h1, hN⟩ := numbering_injOn_and_mem_Icc hD hch
  obtain ⟨k, hk⟩ := exists_heightForm_markedPoint_eq_nat_mul_level (i := i) (ρ := ρ) hD
  obtain ⟨ξ, η, hfr, he, hpe, hxp, hyp, hyp0⟩ := exists_coeffs_of_mem_chartRefinedPoints hChartCoeffsOfCombination hD hch hk (hT.1 hp)
  obtain ⟨ξ', η', -, he', hpe', hxp', hyp', hyp0'⟩ := exists_coeffs_of_mem_chartRefinedPoints hChartCoeffsOfCombination hD hch hk (hT.1 hp')
  have hξ : ξ' = ξ := by
    have : (ξ' : ℚ) = ξ := by rw [← hxp', ← hxp, hx]
    exact_mod_cast this
  rw [hξ] at he' hpe' hxp'
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℤ, s = partialSumInt R (D.ν i) (fun a => (η a : ℤ)) := ⟨_, rfl⟩
  obtain ⟨s', hs'⟩ : ∃ s : ℕ → ℤ, s = partialSumInt R (D.ν i) (fun a => (η' a : ℤ)) := ⟨_, rfl⟩
  have hsvp : ∀ t, D.partialSum i p t = (s t : ℚ) := fun t => by
    rw [partialSum_eq_sum_filter hch hyp hyp0 t, hs]; simp [partialSumInt]
  have hsvp' : ∀ t, D.partialSum i p' t = (s' t : ℚ) := fun t => by
    rw [partialSum_eq_sum_filter hch hyp' hyp0' t, hs']; simp [partialSumInt]
  have hs0 : s 0 = 0 := by rw [hs]; exact partialSumInt_zero R _ _ h1
  have hs'0 : s' 0 = 0 := by rw [hs']; exact partialSumInt_zero R _ _ h1
  have hsc : ∀ m, (∀ a ∈ R, D.ν i a ≠ m + 1) → s (m + 1) = s m := fun m h => by
    rw [hs]; exact partialSumInt_succ_eq_of_forall_ne R _ _ h
  have hs'c : ∀ m, (∀ a ∈ R, D.ν i a ≠ m + 1) → s' (m + 1) = s' m := fun m h => by
    rw [hs']; exact partialSumInt_succ_eq_of_forall_ne R _ _ h
  have hsm : Monotone s := by rw [hs]; exact partialSumInt_monotone R _ fun a _ => Int.natCast_nonneg _
  have hs'm : Monotone s' := by rw [hs']; exact partialSumInt_monotone R _ fun a _ => Int.natCast_nonneg _
  have hstop : ∀ t, D.N ≤ t → s t = s D.N := fun t ht => by
    rw [hs, partialSumInt_eq_sum_of_le R _ _ hN ht, partialSumInt_eq_sum_of_le R _ _ hN le_rfl]
  have hs'top : ∀ t, D.N ≤ t → s' t = s' D.N := fun t ht => by
    rw [hs', partialSumInt_eq_sum_of_le R _ _ hN ht, partialSumInt_eq_sum_of_le R _ _ hN le_rfl]
  have hsN : (k : ℤ) * ξ + s D.N = D.e := by
    rw [hs, partialSumInt_eq_sum_of_le R _ _ hN le_rfl]; exact_mod_cast he
  have hs'N : (k : ℤ) * ξ + s' D.N = D.e := by
    rw [hs', partialSumInt_eq_sum_of_le R _ _ hN le_rfl]; exact_mod_cast he'
  have hd : ∀ a ∈ R, s (D.ν i a) - s (D.ν i a - 1) = η a := fun a ha => by
    rw [hs]; exact partialSumInt_sub_pred_eq R (D.ν i) hinj h1 ha
  have hd' : ∀ a ∈ R, s' (D.ν i a) - s' (D.ν i a - 1) = η' a := fun a ha => by
    rw [hs']; exact partialSumInt_sub_pred_eq R (D.ν i) hinj h1 ha
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℤ, ∀ t, f t = (s t + s' t) / 2 := ⟨_, fun _ => rfl⟩
  obtain ⟨f', hf'⟩ : ∃ f : ℕ → ℤ, ∀ t, f t = (s t + s' t + 1) / 2 := ⟨_, fun _ => rfl⟩
  obtain ⟨r1, hr1B, hxr1, hsr1, hr1e⟩ := exists_mem_chartRefinedPoints_partialSum_eq hChartCoeffsOfCombination hD hch hk ξ hfr f
    (by rw [hf, hs0, hs'0]; rfl) (fun m h => by rw [hf, hf, hsc m h, hs'c m h])
    (fun a b hab => by rw [hf, hf]; have := hsm hab; have := hs'm hab; omega)
    (by rw [hf]; generalize (k : ℤ) * (ξ : ℤ) = c at hsN hs'N ⊢; omega)
  obtain ⟨r2, hr2B, hxr2, hsr2, hr2e⟩ := exists_mem_chartRefinedPoints_partialSum_eq hChartCoeffsOfCombination hD hch hk ξ hfr f'
    (by rw [hf', hs0, hs'0]; rfl) (fun m h => by rw [hf', hf', hsc m h, hs'c m h])
    (fun a b hab => by rw [hf', hf']; have := hsm hab; have := hs'm hab; omega)
    (by rw [hf']; generalize (k : ℤ) * (ξ : ℤ) = c at hsN hs'N ⊢; omega)
  have hco : ∀ a ∈ R, ((f (D.ν i a) - f (D.ν i a - 1) : ℤ) : ℚ) + ((f' (D.ν i a) - f' (D.ν i a - 1) : ℤ) : ℚ)
      = (η a : ℚ) + (η' a : ℚ) := fun a ha => by
    have hz : (f (D.ν i a) - f (D.ν i a - 1)) + (f' (D.ν i a) - f' (D.ν i a - 1)) = (η a : ℤ) + η' a := by
      rw [hf, hf, hf', hf']
      have := hd a ha
      have := hd' a ha
      omega
    have := congrArg (fun z : ℤ => (z : ℚ)) hz
    push_cast at this ⊢
    linarith
  have hsum : r1 + r2 = p + p' := by
    have hS : ∑ a ∈ R, ((f (D.ν i a) - f (D.ν i a - 1) : ℤ) : ℚ) • a +
        ∑ a ∈ R, ((f' (D.ν i a) - f' (D.ν i a - 1) : ℤ) : ℚ) • a =
        ∑ a ∈ R, (η a : ℚ) • a + ∑ a ∈ R, (η' a : ℚ) • a := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [← add_smul, ← add_smul, hco a ha]
    rw [hr1e, hr2e, hpe, hpe']
    calc _ = (ξ : ℚ) • D.markedPoint i ρ + (ξ : ℚ) • D.markedPoint i ρ +
          (∑ a ∈ R, ((f (D.ν i a) - f (D.ν i a - 1) : ℤ) : ℚ) • a +
            ∑ a ∈ R, ((f' (D.ν i a) - f' (D.ν i a - 1) : ℤ) : ℚ) • a) := by abel
      _ = (ξ : ℚ) • D.markedPoint i ρ + (ξ : ℚ) • D.markedPoint i ρ +
          (∑ a ∈ R, (η a : ℚ) • a + ∑ a ∈ R, (η' a : ℚ) • a) := by rw [hS]
      _ = _ := by abel
  have hmid : (fun t => (s t + s' t) / 2) = f := funext fun t => (hf t).symm
  have hmid' : (fun t => (s t + s' t + 1) / 2) = f' := funext fun t => (hf' t).symm
  have hbd : ∀ t ≤ D.N, ∀ t' ≤ D.N, |(s' t' - s t') - (s' t - s t)| ≤ 1 := by
    intro t ht t' ht'
    by_contra hc
    have h2 : (2 : ℤ) ≤ |(s' t' - s t') - (s' t - s t)| := by
      have := not_le.1 hc
      linarith
    have hq := (hMidpointQuadraticDecrease D.N s s').2 ⟨t, ht, t', ht', h2⟩
    rw [hmid, hmid'] at hq
    obtain ⟨α, hα⟩ : ∃ α : RatVec (r i) → ℚ, ∀ a, α a = (if a = p then 1 else 0) + (if a = p' then 1 else 0) :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨lam, hlam⟩ : ∃ α : RatVec (r i) → ℚ, ∀ a,
        α a = (if a = r1 then 1 else 0) + (if a = r2 then 1 else 0) := ⟨_, fun _ => rfl⟩
    have hα0 : ∀ a, 0 ≤ α a := fun a => by rw [hα]; split_ifs <;> norm_num
    have hlam0 : ∀ a, 0 ≤ lam a := fun a => by rw [hlam]; split_ifs <;> norm_num
    have hv : ∑ a ∈ S, α a • a = ∑ a ∈ D.chartRefinedPoints i ρ R, lam a • a := by
      simp only [hα, hlam, add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', if_pos hp, if_pos hp', if_pos hr1B, if_pos hr2B]
      exact hsum.symm
    have hzl : ∑ a ∈ S, α a * D.concaveWeight i a < ∑ a ∈ D.chartRefinedPoints i ρ R, lam a * D.concaveWeight i a := by
      simp only [hα, hlam, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', if_pos hp, if_pos hp', if_pos hr1B, if_pos hr2B]
      unfold SubdivisionStepData.concaveWeight
      rw [hxp, hxp', hxr1, hxr2, partialSumSqDiff_eq_sumSqDiff_of_partialSum_eq D i p s hsvp, partialSumSqDiff_eq_sumSqDiff_of_partialSum_eq D i p' s' hsvp', partialSumSqDiff_eq_sumSqDiff_of_partialSum_eq D i r1 f hsr1,
        partialSumSqDiff_eq_sumSqDiff_of_partialSum_eq D i r2 f' hsr2]
      have : ((sumSqDiff D.N f + sumSqDiff D.N f' : ℤ) : ℚ) < ((sumSqDiff D.N s + sumSqDiff D.N s' : ℤ) : ℚ) := by exact_mod_cast hq
      push_cast at this
      linarith
    exact h20 (r i) (D.chartRefinedPoints i ρ R) S (D.concaveWeight i) α lam hT.1 hα0 hlam0 hv hzl hT
  rcases values_zero_one_or_zero_neg_one_of_eq_apply_ge D.N (fun t => s' t - s t) (by simp [hs0, hs'0])
      (fun t ht => by rw [hstop t ht, hs'top t ht]) hbd with hu | hu
  · left
    intro t
    rw [hsvp t, hsvp' t]
    rcases (hu t : s' t - s t = 0 ∨ s' t - s t = 1) with h | h
    · left; exact_mod_cast cast_sub_eq_of_sub_eq _ _ _ h
    · right; exact_mod_cast cast_sub_eq_of_sub_eq _ _ _ h
  · right
    intro t
    rw [hsvp t, hsvp' t]
    rcases (hu t : s' t - s t = 0 ∨ s' t - s t = -1) with h | h
    · left; exact_mod_cast cast_sub_eq_of_sub_eq (s t) (s' t) 0 (by linarith)
    · right; exact_mod_cast cast_sub_eq_of_sub_eq (s t) (s' t) 1 (by linarith)

end Desingularization.SemistableReduction.RationalConeComplexes
