import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.IntegralPerturbations
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.QuotientTowers
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CyclicPerturbation

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} (a : Fin j)

lemma coeff_comp_shift (hp : 1 ≤ p) (G : GlobalFrames.series j P) (I : Fin j →₀ ℕ) :
    coeff (formalDerivative p a I) (GlobalFrames.comparison (separablePart p a) G) = coeff I G := by
  classical
  rw [coeff_comp]
  rw [tsum_eq_single I]
  · rw [monomial_shift p a hp, coeff_monomial, if_pos rfl, mul_one]
  · intro I' hI'
    rw [monomial_shift p a hp, coeff_monomial, if_neg (fun h => hI' (difference_injective p a hp h).symm), mul_zero]

lemma formalDerivative_apply_self (I : Fin j →₀ ℕ) (hp : 1 ≤ p) : formalDerivative p a I a = p * I a := by
  simp [formalDerivative, add_neg_one_or_one hp]

lemma coeff_comp_shift_of_not_mem (hp : 1 ≤ p) (G : GlobalFrames.series j P) {J : Fin j →₀ ℕ} (hJ : ¬ p ∣ J a) :
    coeff J (GlobalFrames.comparison (separablePart p a) G) = 0 := by
  classical
  rw [coeff_comp]
  have : ∀ I, coeff I G * coeff J (SeriesComposition.monomialSet (separablePart p a) I) = 0 := fun I => by
    rw [monomial_shift p a hp, coeff_monomial, if_neg, mul_zero]
    intro h; apply hJ; rw [h, formalDerivative_apply_self a I hp]; exact dvd_mul_right _ _
  simp [this]

noncomputable def sortedRoots (m : ℕ) (F : GlobalFrames.series j P) : GlobalFrames.series j P :=
  fun I => coeff (formalDerivative p a I + Finsupp.single a m) F

lemma coeff_sorted (m : ℕ) (F : GlobalFrames.series j P) (I : Fin j →₀ ℕ) :
    coeff I (sortedRoots (p := p) a m F) = coeff (formalDerivative p a I + Finsupp.single a m) F := rfl

lemma coeff_X_pow_mul_of_le (m : ℕ) (H : GlobalFrames.series j P) (J : Fin j →₀ ℕ) :
    coeff J ((X a : GlobalFrames.series j P) ^ m * H) =
      if Finsupp.single a m ≤ J then coeff (J - Finsupp.single a m) H else 0 := by
  rw [X_pow_eq, coeff_monomial_mul, one_mul]

lemma sort_eq (hp : 1 ≤ p) (F : GlobalFrames.series j P) :
    F = ∑ m ∈ Finset.range p, (X a : GlobalFrames.series j P) ^ m * GlobalFrames.comparison (separablePart p a) (sortedRoots (p := p) a m F) := by
  classical
  ext J
  rw [map_sum]
  simp only [coeff_X_pow_mul_of_le]
  set r := J a % p
  set q := J a / p
  have hr : r < p := Nat.mod_lt _ (by omega)
  have hJ : J a = p * q + r := (Nat.div_add_mod (J a) p).symm
  rw [Finset.sum_eq_single r]
  · have hle : Finsupp.single a r ≤ J := by
      intro b; simp only [Finsupp.single_apply]; split_ifs with h
      · subst h; omega
      · exact Nat.zero_le _
    rw [if_pos hle]
    have hI0 : J - Finsupp.single a r = formalDerivative p a (J.update a q) := by
      refine Finsupp.ext fun (b : Fin j) => ?_
      simp only [Finsupp.tsub_apply, Finsupp.single_apply, formalDerivative, Finsupp.add_apply,
        Finsupp.update_apply]
      by_cases hb : a = b
      · subst hb; simp; rw [add_neg_one_or_one hp]; omega
      · simp [hb, Ne.symm hb]
    rw [hI0, coeff_comp_shift a hp, coeff_sorted, ← hI0, tsub_add_cancel_of_le hle]
  · intro m hm hmr
    split_ifs with hle
    · apply coeff_comp_shift_of_not_mem a hp
      have hma : m ≤ J a := by have := hle a; simpa using this
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      intro hd
      have hm' : m < p := Finset.mem_range.1 hm
      obtain ⟨k, hk⟩ := hd
      have e1 : J a = m + p * k := by omega
      have e2 : (m + p * k) % p = m := by rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hm'
      apply hmr
      show m = J a % p
      rw [e1, e2]
    · rfl
  · intro h; exact absurd (Finset.mem_range.2 hr) h

end


section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} (a : Fin j)

lemma norm_coeff_sorted_le {F : GlobalFrames.series j P} (hF : IsBounded F) (m : ℕ) (I : Fin j →₀ ℕ) :
    ‖coeff I (sortedRoots (p := p) a m F)‖ ≤ supNorm F := norm_coeff_le_supNorm hF _

lemma hasBoundedCoeffs_sorted {F : GlobalFrames.series j P} (hF : IsBounded F) (m : ℕ) : IsBounded (sortedRoots (p := p) a m F) :=
  hasBoundedCoeffs_of_le (norm_coeff_sorted_le a hF m)

lemma supNorm_sorted_le {F : GlobalFrames.series j P} (hF : IsBounded F) (m : ℕ) : supNorm (sortedRoots (p := p) a m F) ≤ supNorm F :=
  supNorm_le (supNorm_nonneg F) (norm_coeff_sorted_le a hF m)

lemma norm_coeff_comp_shift_le (hp : 1 ≤ p) {G : GlobalFrames.series j P} (hG : IsBounded G) (J : Fin j →₀ ℕ) :
    ‖coeff J (GlobalFrames.comparison (separablePart p a) G)‖ ≤ supNorm G := by
  classical
  rw [coeff_comp]
  refine norm_tsum_le_of_le (supNorm_nonneg G) (fun I => ?_)
  rw [monomial_shift p a hp, coeff_monomial]
  split_ifs
  · rw [mul_one]; exact norm_coeff_le_supNorm hG I
  · rw [mul_zero, norm_zero]; exact supNorm_nonneg G

lemma isIntegral_X_pow (m : Fin j) (n : ℕ) : GlobalFrames.IsIntegral ((X m : GlobalFrames.series j P) ^ n) := by
  induction n with
  | zero => simpa using isIntegral_one
  | succ n ih => rw [pow_succ]; exact isIntegral_mul ih (isIntegral_X m)

lemma isPerturbation_series {π : P} (hπ : ‖π‖ ≤ 1) (m : Fin j) :
    perturbation (π ^ (p - 1)) (Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier p a π m : GlobalFrames.series j P) (separablePart p a m) := by
  have hc : ‖π ^ (p - 1)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hπ
  have hXp : GlobalFrames.IsIntegral ((X m : GlobalFrames.series j P) ^ p) := isIntegral_X_pow m p
  unfold Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier separablePart
  split_ifs with h
  · refine ⟨?_, hXp, -X m, fun I => by rw [map_neg, norm_neg]; exact isIntegral_X m I, by ring⟩
    rw [sub_eq_add_neg]
    exact isIntegral_add hXp (fun I => by rw [map_neg, norm_neg]; exact isIntegral_mul (isIntegral_C hc) (isIntegral_X m) I)
  · exact ⟨isIntegral_X m, isIntegral_X m, 0, fun I => by simp, by simp⟩

lemma isAdmissible_series (hp : 1 ≤ p) {π : P} (hπ : ‖π‖ ≤ 1) :
    IsAdmissible 0 (Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier p a π : Fin j → GlobalFrames.series j P) := fun m =>
  ⟨(isPerturbation_series a hπ m).1, by
    unfold Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier; split_ifs <;> simp [zero_pow (show p ≠ 0 by omega)]⟩

lemma isAdmissible_shift (hp : 1 ≤ p) : IsAdmissible 0 (separablePart (P := P) p a) := fun m => by
  refine ⟨?_, ?_⟩
  · unfold separablePart; split_ifs
    · exact isIntegral_X_pow m p
    · exact isIntegral_X m
  · unfold separablePart; split_ifs
    · simp [zero_pow (show p ≠ 0 by omega)]
    · simp

variable [CompleteSpace P]

lemma norm_coeff_series_sub_shift_le (hp : 1 ≤ p) {π : P} (hπ : ‖π‖ ≤ 1) {G : GlobalFrames.series j P} (hG : IsBounded G) (J : Fin j →₀ ℕ) :
    ‖coeff J (GlobalFrames.comparison (Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier p a π) G) - coeff J (GlobalFrames.comparison (separablePart p a) G)‖ ≤ ‖π ^ (p - 1)‖ * supNorm G := by
  have hs1 := summable_comp (isAdmissible_series (p := p) a hp hπ) le_rfl zero_lt_one hG J
  have hs2 := summable_comp (isAdmissible_shift (P := P) (p := p) a hp) le_rfl zero_lt_one hG J
  rw [coeff_comp, coeff_comp, ← hs1.tsum_sub hs2]
  refine norm_tsum_le_of_le (mul_nonneg (norm_nonneg _) (supNorm_nonneg G)) (fun I => ?_)
  obtain ⟨-, -, R, hR, hRe⟩ := perturbation.monomial (le_of_eq_of_le (norm_pow _ _) (pow_le_one₀ (norm_nonneg _) hπ))
    (isPerturbation_series a hπ) I
  rw [← mul_sub, hRe, map_add, add_sub_cancel_left, coeff_C_mul, norm_mul, norm_mul, mul_comm]
  have h1 : ‖π ^ (p - 1)‖ * ‖coeff J R‖ ≤ ‖π ^ (p - 1)‖ :=
    le_trans (mul_le_mul_of_nonneg_left (hR J) (norm_nonneg _)) (by rw [mul_one])
  exact mul_le_mul h1 (norm_coeff_le_supNorm hG I) (norm_nonneg _) (norm_nonneg _)

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CyclicPerturbation
