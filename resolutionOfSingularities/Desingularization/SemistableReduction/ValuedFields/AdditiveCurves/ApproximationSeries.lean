import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.CharacteristicPolynomialError
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CyclicPerturbation

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] (a : Fin j) (π : P)

lemma comp_sub {ρ : ℝ} {τ : Fin j → GlobalFrames.series j P} (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {f g : GlobalFrames.series j P} (hf : IsBounded f) (hg : IsBounded g) :
    GlobalFrames.comparison τ (f - g) = GlobalFrames.comparison τ f - GlobalFrames.comparison τ g := by
  have := comp_add hτ hρ0 hρ1 (hasBoundedCoeffs_sub hf hg) hg
  rw [sub_add_cancel] at this; rw [this]; ring

noncomputable def firstSeries (F : GlobalFrames.series j P) (n : ℕ) : GlobalFrames.series j P := (errorTerm (p := p) a π)^[n] F

lemma approxSeq_succ (F : GlobalFrames.series j P) (n : ℕ) :
    firstSeries (p := p) a π F (n + 1) = errorTerm (p := p) a π (firstSeries (p := p) a π F n) := by
  unfold firstSeries; rw [Function.iterate_succ_apply']

lemma approxSeq_zero (F : GlobalFrames.series j P) : firstSeries (p := p) a π F 0 = F := rfl

lemma approxSeq_bounded (hπ : ‖π‖ < 1) {F : GlobalFrames.series j P} (hF : IsBounded F) (n : ℕ) :
    IsBounded (firstSeries (p := p) a π F n) ∧ supNorm (firstSeries (p := p) a π F n) ≤ ‖π‖ ^ n * supNorm F := by
  induction n with
  | zero => exact ⟨hF, by simp [approxSeq_zero]⟩
  | succ n ih =>
    rw [approxSeq_succ]
    refine ⟨hasBoundedCoeffs_error a π hπ.le ih.1,
      supNorm_le (mul_nonneg (pow_nonneg (norm_nonneg _) _) (supNorm_nonneg F)) (fun J => ?_)⟩
    refine le_trans (norm_coeff_error_le a π hπ.le ih.1 J) ?_
    rw [pow_succ, mul_comm (‖π‖ ^ n) ‖π‖, mul_assoc]
    exact mul_le_mul_of_nonneg_left ih.2 (norm_nonneg _)

noncomputable def secondSeries (F : GlobalFrames.series j P) (m : ℕ) : GlobalFrames.series j P :=
  fun I => ∑' n, coeff I (sortedRoots (p := p) a m (firstSeries (p := p) a π F n))

lemma norm_term_le (hπ : ‖π‖ < 1) {F : GlobalFrames.series j P} (hF : IsBounded F) (m n : ℕ) (I : Fin j →₀ ℕ) :
    ‖coeff I (sortedRoots (p := p) a m (firstSeries (p := p) a π F n))‖ ≤ supNorm F * ‖π‖ ^ n := by
  refine le_trans (norm_coeff_sorted_le a (approxSeq_bounded a π hπ hF n).1 m I) ?_
  rw [mul_comm]; exact (approxSeq_bounded a π hπ hF n).2

lemma summable_term (hπ : ‖π‖ < 1) {F : GlobalFrames.series j P} (hF : IsBounded F) (m : ℕ) (I : Fin j →₀ ℕ) :
    Summable fun n => coeff I (sortedRoots (p := p) a m (firstSeries (p := p) a π F n)) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg _) hπ).mul_left (supNorm F))
    (norm_term_le a π hπ hF m · I)

lemma coeff_correctionSeq (F : GlobalFrames.series j P) (m : ℕ) (I : Fin j →₀ ℕ) :
    coeff I (secondSeries (p := p) a π F m) = ∑' n, coeff I (sortedRoots (p := p) a m (firstSeries (p := p) a π F n)) := rfl

lemma hasBoundedCoeffs_correctionSeq (hπ : ‖π‖ < 1) {F : GlobalFrames.series j P} (hF : IsBounded F) (m : ℕ) : IsBounded (secondSeries (p := p) a π F m) :=
  hasBoundedCoeffs_of_le (C := supNorm F) fun I => by
    rw [coeff_correctionSeq]
    refine norm_tsum_le_of_le (supNorm_nonneg F) (fun n => le_trans (norm_term_le a π hπ hF m n I) ?_)
    exact mul_le_of_le_one_right (supNorm_nonneg F) (pow_le_one₀ (norm_nonneg _) hπ.le)

noncomputable def thirdSeries (F : GlobalFrames.series j P) (N m : ℕ) : GlobalFrames.series j P :=
  ∑ n ∈ Finset.range N, sortedRoots (p := p) a m (firstSeries (p := p) a π F n)

lemma hasBoundedCoeffs_remainderSeq (hπ : ‖π‖ < 1) {F : GlobalFrames.series j P} (hF : IsBounded F) (N m : ℕ) : IsBounded (thirdSeries (p := p) a π F N m) :=
  hasBoundedCoeffs_sum _ _ fun n _ => hasBoundedCoeffs_sorted a (approxSeq_bounded a π hπ hF n).1 m

lemma sum_telescope (hπ : ‖π‖ < 1) {F : GlobalFrames.series j P} (hF : IsBounded F) (N : ℕ) :
    ∑ m ∈ Finset.range p, GlobalFrames.comparison (Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier p a π) (thirdSeries (p := p) a π F N m) * characteristicPolynomial a π m =
      F - firstSeries (p := p) a π F N := by
  have hA := isAdmissible_series (p := p) a hp.out.one_lt.le (π := π) hπ.le
  induction N with
  | zero => simp [thirdSeries, comp_zero, approxSeq_zero]
  | succ N ih =>
    have e : ∀ m, thirdSeries (p := p) a π F (N + 1) m =
        thirdSeries (p := p) a π F N m + sortedRoots (p := p) a m (firstSeries (p := p) a π F N) := fun m => by
      simp [thirdSeries, Finset.sum_range_succ]
    simp only [e]
    rw [approxSeq_succ]
    have h2 : ∀ m ∈ Finset.range p, GlobalFrames.comparison (Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier p a π) (thirdSeries (p := p) a π F N m +
        sortedRoots (p := p) a m (firstSeries (p := p) a π F N)) * characteristicPolynomial a π m =
        GlobalFrames.comparison (Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier p a π) (thirdSeries (p := p) a π F N m) * characteristicPolynomial a π m +
        GlobalFrames.comparison (Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier p a π) (sortedRoots (p := p) a m (firstSeries (p := p) a π F N)) * characteristicPolynomial a π m :=
      fun m _ => by
        rw [comp_add hA le_rfl zero_lt_one (hasBoundedCoeffs_remainderSeq a π hπ hF N m)
          (hasBoundedCoeffs_sorted a (approxSeq_bounded a π hπ hF N).1 m), add_mul]
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, ih, errorTerm]
    ring

end

lemma norm_sub_le_max {P : Type u} [NormedField P] [IsUltrametricDist P] (x y : P) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max x (-y)

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] (a : Fin j) (π : P)

lemma norm_tail_le (hπ : ‖π‖ < 1) {F : GlobalFrames.series j P} (hF : IsBounded F) (m N : ℕ) (I : Fin j →₀ ℕ) :
    ‖coeff I (secondSeries (p := p) a π F m - thirdSeries (p := p) a π F N m)‖ ≤ supNorm F * ‖π‖ ^ N := by
  have hs := summable_term (p := p) a π hπ hF m I
  have e := hs.sum_add_tsum_nat_add N
  rw [map_sub, coeff_correctionSeq, thirdSeries, map_sum, ← e, add_sub_cancel_left]
  refine norm_tsum_le_of_le (mul_nonneg (supNorm_nonneg F) (pow_nonneg (norm_nonneg _) _)) (fun n => ?_)
  refine le_trans (norm_term_le (p := p) a π hπ hF m (n + N) I) ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hπ.le (by omega))
    (supNorm_nonneg F)

theorem surjective (hπ : ‖π‖ < 1) {F : GlobalFrames.series j P} (hF : IsBounded F) :
    F = ∑ m ∈ Finset.range p, GlobalFrames.comparison (Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier p a π) (secondSeries (p := p) a π F m) * characteristicPolynomial a π m := by
  have hA := isAdmissible_series (p := p) a hp.out.one_lt.le (π := π) hπ.le
  set Ψ := ∑ m ∈ Finset.range p, GlobalFrames.comparison (Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier p a π) (secondSeries (p := p) a π F m) * characteristicPolynomial a π m
  have hC : 0 ≤ supNorm F := supNorm_nonneg F
  have key : ∀ N, F - Ψ = firstSeries (p := p) a π F N - ∑ m ∈ Finset.range p,
      GlobalFrames.comparison (Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier p a π) (secondSeries (p := p) a π F m - thirdSeries (p := p) a π F N m) * characteristicPolynomial a π m := by
    intro N
    have h1 : ∀ m ∈ Finset.range p, GlobalFrames.comparison (Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier p a π) (secondSeries (p := p) a π F m) * characteristicPolynomial a π m =
        GlobalFrames.comparison (Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier p a π) (secondSeries (p := p) a π F m - thirdSeries (p := p) a π F N m) * characteristicPolynomial a π m +
        GlobalFrames.comparison (Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier p a π) (thirdSeries (p := p) a π F N m) * characteristicPolynomial a π m := fun m _ => by
      rw [comp_sub hA le_rfl zero_lt_one (hasBoundedCoeffs_correctionSeq (p := p) a π hπ hF m) (hasBoundedCoeffs_remainderSeq (p := p) a π hπ hF N m)]; ring
    simp only [Ψ]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, sum_telescope a π hπ hF N]
    ring
  ext J
  have hz : coeff J (F - Ψ) = 0 := by
    refine eq_zero_of_norm_le_pow (A := supNorm F) (norm_nonneg π) hπ (fun N => ?_)
    rw [key N]
    have hb : 0 ≤ supNorm F * ‖π‖ ^ N := mul_nonneg hC (pow_nonneg (norm_nonneg _) _)
    rw [map_sub]
    refine le_trans (norm_sub_le_max _ _) (max_le ?_ ?_)
    · refine le_trans (norm_coeff_le_supNorm (approxSeq_bounded a π hπ hF N).1 J) ?_
      rw [mul_comm]; exact (approxSeq_bounded a π hπ hF N).2
    · refine norm_coeff_sum_le _ _ hb (fun m _ I => ?_) J
      have hD : IsBounded (secondSeries (p := p) a π F m - thirdSeries (p := p) a π F N m) :=
        hasBoundedCoeffs_sub (hasBoundedCoeffs_correctionSeq (p := p) a π hπ hF m) (hasBoundedCoeffs_remainderSeq (p := p) a π hπ hF N m)
      have h1 : ∀ K, ‖coeff K (GlobalFrames.comparison (Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier p a π)
          (secondSeries (p := p) a π F m - thirdSeries (p := p) a π F N m))‖ ≤ supNorm F * ‖π‖ ^ N := fun K =>
        le_trans (norm_coeff_le_supNorm (hasBoundedCoeffs_comp hA le_rfl zero_le_one hD) K)
          (le_trans (supNorm_comp_le hA le_rfl zero_le_one hD) (supNorm_le hb (norm_tail_le a π hπ hF m N)))
      have := norm_coeff_mul_le hb zero_le_one h1 (isPerturbation_C a π hπ.le m).1 I
      rwa [mul_one] at this
  rw [map_sub, sub_eq_zero] at hz
  exact hz

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CyclicPerturbation
