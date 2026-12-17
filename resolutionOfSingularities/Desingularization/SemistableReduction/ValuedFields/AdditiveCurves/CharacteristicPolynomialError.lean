import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SortedRootsSeries
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CyclicPerturbation

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} (a : Fin j) (π : P)

lemma norm_natCast_le_one (n : ℕ) : ‖(n : P)‖ ≤ 1 :=
  (isUltrametricDist_iff_forall_norm_natCast_le_one.1 inferInstance) n

noncomputable def characteristicPolynomial (m : ℕ) : GlobalFrames.series j P := ∏ i ∈ Finset.range m, (X a - C ((i : P) * π))

lemma isPerturbation_C (hπ : ‖π‖ ≤ 1) (m : ℕ) : perturbation π (characteristicPolynomial a π m) ((X a : GlobalFrames.series j P) ^ m) := by
  unfold characteristicPolynomial
  rw [show (X a : GlobalFrames.series j P) ^ m = ∏ _i ∈ Finset.range m, (X a : GlobalFrames.series j P) by simp]
  refine perturbation.prod hπ _ _ _ (fun i _ => ⟨?_, isIntegral_X a, -C (i : P), ?_, ?_⟩)
  · rw [sub_eq_add_neg]
    refine isIntegral_add (isIntegral_X a) (fun I => ?_)
    rw [map_neg, norm_neg]
    refine isIntegral_C ?_ I
    rw [norm_mul]
    nlinarith [norm_natCast_le_one (P := P) i, norm_nonneg (i : P), norm_nonneg π]
  · exact fun I => by rw [map_neg, norm_neg]; exact isIntegral_C (norm_natCast_le_one i) I
  · rw [map_mul]; ring

lemma norm_coeff_sum_le {ι : Type*} (s : Finset ι) (f : ι → GlobalFrames.series j P) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ∀ I, ‖coeff I (f i)‖ ≤ C) (I : Fin j →₀ ℕ) : ‖coeff I (∑ i ∈ s, f i)‖ ≤ C := by
  rw [map_sum]; exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC (fun i hi => h i hi I)

variable [CompleteSpace P] [hp : Fact p.Prime]

noncomputable def errorTerm (F : GlobalFrames.series j P) : GlobalFrames.series j P :=
  F - ∑ m ∈ Finset.range p, GlobalFrames.comparison (Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier p a π) (sortedRoots (p := p) a m F) * characteristicPolynomial a π m

lemma hasBoundedCoeffs_error (hπ : ‖π‖ ≤ 1) {F : GlobalFrames.series j P} (hF : IsBounded F) : IsBounded (errorTerm (p := p) a π F) := by
  unfold errorTerm
  refine hasBoundedCoeffs_sub hF (hasBoundedCoeffs_sum _ _ fun m _ => hasBoundedCoeffs_mul ?_ ?_)
  · exact hasBoundedCoeffs_comp (isAdmissible_series (p := p) a hp.out.one_lt.le hπ) le_rfl zero_le_one (hasBoundedCoeffs_sorted a hF m)
  · exact hasBoundedCoeffs_of_le (isPerturbation_C a π hπ m).1

lemma norm_coeff_error_le (hπ : ‖π‖ ≤ 1) {F : GlobalFrames.series j P} (hF : IsBounded F) (J : Fin j →₀ ℕ) :
    ‖coeff J (errorTerm (p := p) a π F)‖ ≤ ‖π‖ * supNorm F := by
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have hC : 0 ≤ ‖π‖ * supNorm F := mul_nonneg (norm_nonneg _) (supNorm_nonneg F)
  have hsort := sort_eq (P := P) a hp1 F
  have e : errorTerm (p := p) a π F = ∑ m ∈ Finset.range p,
      (((X a : GlobalFrames.series j P) ^ m - characteristicPolynomial a π m) * GlobalFrames.comparison (separablePart p a) (sortedRoots (p := p) a m F) +
        characteristicPolynomial a π m * (GlobalFrames.comparison (separablePart p a) (sortedRoots (p := p) a m F) -
          GlobalFrames.comparison (Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier p a π) (sortedRoots (p := p) a m F))) := by
    unfold errorTerm
    calc F - ∑ m ∈ Finset.range p, GlobalFrames.comparison (Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier p a π) (sortedRoots (p := p) a m F) * characteristicPolynomial a π m
        = (∑ m ∈ Finset.range p, (X a : GlobalFrames.series j P) ^ m * GlobalFrames.comparison (separablePart p a) (sortedRoots (p := p) a m F)) -
          ∑ m ∈ Finset.range p, GlobalFrames.comparison (Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier p a π) (sortedRoots (p := p) a m F) * characteristicPolynomial a π m := by
          rw [← hsort]
      _ = _ := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun m _ => by ring)
  rw [e]
  refine norm_coeff_sum_le _ _ hC (fun m _ I => ?_) J
  obtain ⟨hc, -, R, hR, hRe⟩ := isPerturbation_C a π hπ m
  have hS := hasBoundedCoeffs_sorted (p := p) a hF m
  rw [map_add]
  refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
  · have h1 : ∀ K, ‖coeff K ((X a : GlobalFrames.series j P) ^ m - characteristicPolynomial a π m)‖ ≤ ‖π‖ := fun K => by
      rw [hRe, sub_add_cancel_left, map_neg, norm_neg, coeff_C_mul, norm_mul]
      exact le_trans (mul_le_mul_of_nonneg_left (hR K) (norm_nonneg _)) (by rw [mul_one])
    have h2 : ∀ K, ‖coeff K (GlobalFrames.comparison (separablePart p a) (sortedRoots (p := p) a m F))‖ ≤ supNorm F := fun K =>
      le_trans (norm_coeff_comp_shift_le a hp1 hS K) (supNorm_sorted_le a hF m)
    exact norm_coeff_mul_le (norm_nonneg _) (supNorm_nonneg F) h1 h2 I
  · have h2 : ∀ K, ‖coeff K (GlobalFrames.comparison (separablePart p a) (sortedRoots (p := p) a m F) -
        GlobalFrames.comparison (Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier p a π) (sortedRoots (p := p) a m F))‖ ≤ ‖π‖ * supNorm F := fun K => by
      rw [map_sub, norm_sub_rev]
      refine le_trans (norm_coeff_series_sub_shift_le a hp1 hπ hS K) ?_
      refine mul_le_mul ?_ (supNorm_sorted_le a hF m) (supNorm_nonneg _) (norm_nonneg _)
      rw [norm_pow]
      exact pow_le_of_le_one (norm_nonneg _) hπ (by have := hp.out.two_le; omega)
    have := norm_coeff_mul_le zero_le_one hC hc h2 I
    rwa [one_mul] at this

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CyclicPerturbation
