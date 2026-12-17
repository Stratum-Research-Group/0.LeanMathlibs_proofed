import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.SupNormOfMaps
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma monomialSubst_single (τ : Fin j → series j P) (m : Fin j) (e : ℕ) :
    monomialSet τ (Finsupp.single m e) = τ m ^ e := by
  simp [monomialSet, Finsupp.prod_single_index]

lemma isIntegral_X (m : Fin j) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (X m : series j P) := fun I =>
  (norm_coeff_le_supNorm (hasBoundedCoeffs_X m) I).trans (supNorm_X m).le

lemma norm_pow_le_of_le {a : series j P} (ha : IsBounded a) (ha1 : supNorm a ≤ 1) (e : ℕ) : supNorm (a ^ e) ≤ 1 :=
  (supNorm_pow ha e).le.trans (pow_le_one₀ (supNorm_nonneg _) ha1)

lemma norm_mul_le_of_le {a b : series j P} (ha : IsBounded a) (hb : IsBounded b) (ha1 : supNorm a ≤ 1)
    (hb1 : supNorm b ≤ 1) : supNorm (a * b) ≤ 1 :=
  (supNorm_mul_le ha hb).trans (by nlinarith [supNorm_nonneg a, supNorm_nonneg b])

lemma norm_mul_sub_le {A B A' B' : series j P} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hA : IsBounded A) (hB : IsBounded B) (hA' : IsBounded A') (hB' : IsBounded B')
    (hA1 : supNorm A ≤ 1) (hB1 : supNorm B' ≤ 1)
    (hAA : supNorm (A - A') ≤ ρ) (hBB : supNorm (B - B') ≤ ρ) :
    supNorm (A * B - A' * B') ≤ ρ := by
  have e : A * B - A' * B' = A * (B - B') + (A - A') * B' := by ring
  rw [e]
  refine (supNorm_add_le (hasBoundedCoeffs_mul hA (hasBoundedCoeffs_sub hB hB')) (hasBoundedCoeffs_mul (hasBoundedCoeffs_sub hA hA') hB')).trans
    (max_le ?_ ?_)
  · calc supNorm (A * (B - B')) ≤ supNorm A * supNorm (B - B') := supNorm_mul_le hA (hasBoundedCoeffs_sub hB hB')
      _ ≤ 1 * ρ := mul_le_mul hA1 hBB (supNorm_nonneg _) zero_le_one
      _ = ρ := one_mul ρ
  · calc supNorm ((A - A') * B') ≤ supNorm (A - A') * supNorm B' := supNorm_mul_le (hasBoundedCoeffs_sub hA hA') hB'
      _ ≤ ρ * 1 := mul_le_mul hAA hB1 (supNorm_nonneg _) hρ0
      _ = ρ := mul_one ρ

lemma norm_pow_sub_le {a x : series j P} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (ha : IsBounded a) (hx : IsBounded x)
    (ha1 : supNorm a ≤ 1) (hx1 : supNorm x ≤ 1) (hax : supNorm (a - x) ≤ ρ) (e : ℕ) :
    supNorm (a ^ e - x ^ e) ≤ ρ := by
  induction e with
  | zero => simp [supNorm_zero, hρ0]
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact norm_mul_sub_le hρ0 (hasBoundedCoeffs_pow ha e) ha (hasBoundedCoeffs_pow hx e) hx (norm_pow_le_of_le ha ha1 e) hx1 ih hax

lemma norm_monomialSubst_sub_le {δ : Fin j → series j P} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hδ : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (δ m))
    (hd : ∀ m, supNorm (δ m - X m) ≤ ρ) (I : Fin j →₀ ℕ) :
    supNorm (monomialSet δ I - monomialSet (fun m => X m) I) ≤ ρ ∧ IsBounded (monomialSet δ I) ∧ supNorm (monomialSet δ I) ≤ 1 ∧
      IsBounded (monomialSet (fun m => (X m : series j P)) I) ∧ supNorm (monomialSet (fun m => (X m : series j P)) I) ≤ 1 := by
  refine Finsupp.induction I ?_ ?_
  · simp only [monomialSum_zero, sub_self, supNorm_zero, supNorm_one]
    exact ⟨hρ0, hasBoundedCoeffs_one, le_rfl, hasBoundedCoeffs_one, le_rfl⟩
  · intro m e I _ _ ih
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    rw [monomialSum_add, monomialSum_add, monomialSubst_single, monomialSubst_single]
    have hdb : IsBounded (δ m) := ⟨1, hδ m⟩
    have hd1 : supNorm (δ m) ≤ 1 := supNorm_le zero_le_one (hδ m)
    have hxb : IsBounded (X m : series j P) := hasBoundedCoeffs_X m
    have hx1 : supNorm (X m : series j P) ≤ 1 := (supNorm_X m).le
    refine ⟨norm_mul_sub_le hρ0 (hasBoundedCoeffs_pow hdb e) h2 (hasBoundedCoeffs_pow hxb e) h4 (norm_pow_le_of_le hdb hd1 e) h5
      (norm_pow_sub_le hρ0 hdb hxb hd1 hx1 (hd m) e) h1, hasBoundedCoeffs_mul (hasBoundedCoeffs_pow hdb e) h2,
      norm_mul_le_of_le (hasBoundedCoeffs_pow hdb e) h2 (norm_pow_le_of_le hdb hd1 e) h3, hasBoundedCoeffs_mul (hasBoundedCoeffs_pow hxb e) h4,
      norm_mul_le_of_le (hasBoundedCoeffs_pow hxb e) h4 (norm_pow_le_of_le hxb hx1 e) h5⟩

lemma isAdmissible_of_norm_le {δ : Fin j → series j P} {ρ : ℝ} (hδ : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (δ m))
    (hd : ∀ m, supNorm (δ m - X m) ≤ ρ) : IsAdmissible ρ δ := fun m => ⟨hδ m, by
  have h := norm_coeff_le_supNorm (hasBoundedCoeffs_sub ⟨1, hδ m⟩ (hasBoundedCoeffs_X m)) (0 : Fin j →₀ ℕ)
  rw [coeff_zero_eq_constantCoeff_apply, map_sub, constantCoeff_X, sub_zero] at h
  exact h.trans (hd m)⟩

lemma isAdmissible_X {ρ : ℝ} (hρ0 : 0 ≤ ρ) : IsAdmissible ρ (fun m => (X m : series j P)) := fun m =>
  ⟨isIntegral_X m, by rw [constantCoeff_X, norm_zero]; exact hρ0⟩

variable [CompleteSpace P]

lemma lipschitzWith_evalAt {δ : Fin j → series j P} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (δ m))
    (hd : ∀ m, supNorm (δ m - X m) ≤ ρ) {f : series j P} (hf : IsBounded f) (J : Fin j →₀ ℕ) :
    ‖coeff J (comparison δ f - f)‖ ≤ ρ * supNorm f := by
  have hA : IsAdmissible ρ δ := isAdmissible_of_norm_le hδ hd
  have hX : IsAdmissible ρ (fun m => (X m : series j P)) := isAdmissible_X hρ0
  have e : comparison δ f - f = comparison δ f - comparison (fun m => X m) f := by rw [comp_X_eq_self]
  rw [e, map_sub, coeff_comp, coeff_comp,
    ← (summable_comp hA hρ0 hρ1 hf J).tsum_sub (summable_comp hX hρ0 hρ1 hf J)]
  refine norm_tsum_le_of_le (mul_nonneg hρ0 (supNorm_nonneg f)) fun I => ?_
  rw [← mul_sub, ← map_sub, norm_mul, mul_comm ρ]
  obtain ⟨h1, h2, -, h4, -⟩ := norm_monomialSubst_sub_le hρ0 hδ hd I
  exact mul_le_mul (norm_coeff_le_supNorm hf I) ((norm_coeff_le_supNorm (hasBoundedCoeffs_sub h2 h4) J).trans h1) (norm_nonneg _)
    (supNorm_nonneg f)

lemma lipschitzWith_supNorm {δ : Fin j → series j P} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (δ m))
    (hd : ∀ m, supNorm (δ m - X m) ≤ ρ) {f : series j P} (hf : IsBounded f) :
    supNorm (comparison δ f - f) ≤ ρ * supNorm f :=
  supNorm_le (mul_nonneg hρ0 (supNorm_nonneg f)) (lipschitzWith_evalAt hρ0 hρ1 hδ hd hf)

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
