import Desingularization.LogResolution.IsometricExtensions.SeriesBaseChange
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma monomialSubst_single_eq_pow (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : Fin j) (e : ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ (Finsupp.single m e) = τ m ^ e := by
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Finsupp.prod_single_index]

lemma hasIntegralCoeffs_X (m : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun I =>
  (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m) I).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X m).le

lemma supNorm_pow_le_one {a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (ha : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs a) (ha1 : Desingularization.NonarchimedeanAnalysis.supNorm a ≤ 1) (e : ℕ) : Desingularization.NonarchimedeanAnalysis.supNorm (a ^ e) ≤ 1 :=
  (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pow ha e).le.trans (pow_le_one₀ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) ha1)

lemma supNorm_mul_le_one {a b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (ha : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs a) (hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs b) (ha1 : Desingularization.NonarchimedeanAnalysis.supNorm a ≤ 1)
    (hb1 : Desingularization.NonarchimedeanAnalysis.supNorm b ≤ 1) : Desingularization.NonarchimedeanAnalysis.supNorm (a * b) ≤ 1 :=
  (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le ha hb).trans (by nlinarith [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg b])

lemma supNorm_mul_sub_mul_le_of_le_one {A B A' B' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hA : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs A) (hB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs B) (hA' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs A') (hB' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs B')
    (hA1 : Desingularization.NonarchimedeanAnalysis.supNorm A ≤ 1) (hB1 : Desingularization.NonarchimedeanAnalysis.supNorm B' ≤ 1)
    (hAA : Desingularization.NonarchimedeanAnalysis.supNorm (A - A') ≤ ρ) (hBB : Desingularization.NonarchimedeanAnalysis.supNorm (B - B') ≤ ρ) :
    Desingularization.NonarchimedeanAnalysis.supNorm (A * B - A' * B') ≤ ρ := by
  have e : A * B - A' * B' = A * (B - B') + (A - A') * B' := by ring
  rw [e]
  refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hA (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hB hB')) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hA hA') hB')).trans
    (max_le ?_ ?_)
  · calc Desingularization.NonarchimedeanAnalysis.supNorm (A * (B - B')) ≤ Desingularization.NonarchimedeanAnalysis.supNorm A * Desingularization.NonarchimedeanAnalysis.supNorm (B - B') := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le hA (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hB hB')
      _ ≤ 1 * ρ := mul_le_mul hA1 hBB (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) zero_le_one
      _ = ρ := one_mul ρ
  · calc Desingularization.NonarchimedeanAnalysis.supNorm ((A - A') * B') ≤ Desingularization.NonarchimedeanAnalysis.supNorm (A - A') * Desingularization.NonarchimedeanAnalysis.supNorm B' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hA hA') hB'
      _ ≤ ρ * 1 := mul_le_mul hAA hB1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) hρ0
      _ = ρ := mul_one ρ

lemma supNorm_pow_sub_pow_le_of_le_one {a x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (ha : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs a) (hx : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs x)
    (ha1 : Desingularization.NonarchimedeanAnalysis.supNorm a ≤ 1) (hx1 : Desingularization.NonarchimedeanAnalysis.supNorm x ≤ 1) (hax : Desingularization.NonarchimedeanAnalysis.supNorm (a - x) ≤ ρ) (e : ℕ) :
    Desingularization.NonarchimedeanAnalysis.supNorm (a ^ e - x ^ e) ≤ ρ := by
  induction e with
  | zero => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero, hρ0]
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact supNorm_mul_sub_mul_le_of_le_one hρ0 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow ha e) ha (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hx e) hx (supNorm_pow_le_one ha ha1 e) hx1 ih hax

lemma supNorm_monomialSubst_sub_X_le_and_bounded {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hδ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (δ m))
    (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ρ) (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst δ I - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => X m) I) ≤ ρ ∧ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst δ I) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst δ I) ≤ 1 ∧
      Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) I) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) I) ≤ 1 := by
  refine Finsupp.induction I ?_ ?_
  · simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_zero, sub_self, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_one]
    exact ⟨hρ0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one, le_rfl, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one, le_rfl⟩
  · intro m e I _ _ ih
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_add, monomialSubst_single_eq_pow, monomialSubst_single_eq_pow]
    have hdb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ m) := ⟨1, hδ m⟩
    have hd1 : Desingularization.NonarchimedeanAnalysis.supNorm (δ m) ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hδ m)
    have hxb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m
    have hx1 : Desingularization.NonarchimedeanAnalysis.supNorm (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ≤ 1 := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X m).le
    refine ⟨supNorm_mul_sub_mul_le_of_le_one hρ0 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hdb e) h2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hxb e) h4 (supNorm_pow_le_one hdb hd1 e) h5
      (supNorm_pow_sub_pow_le_of_le_one hρ0 hdb hxb hd1 hx1 (hd m) e) h1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hdb e) h2,
      supNorm_mul_le_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hdb e) h2 (supNorm_pow_le_one hdb hd1 e) h3, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hxb e) h4,
      supNorm_mul_le_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hxb e) h4 (supNorm_pow_le_one hxb hx1 e) h5⟩

lemma isAdmissibleSubst_of_supNorm_sub_X_le {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {ρ : ℝ} (hδ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (δ m))
    (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ρ) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ δ := fun m => ⟨hδ m, by
  have h := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ⟨1, hδ m⟩ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)) (0 : Fin j →₀ ℕ)
  rw [coeff_zero_eq_constantCoeff_apply, map_sub, constantCoeff_X, sub_zero] at h
  exact h.trans (hd m)⟩

lemma isAdmissibleSubst_X {ρ : ℝ} (hρ0 : 0 ≤ ρ) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := fun m =>
  ⟨hasIntegralCoeffs_X m, by rw [constantCoeff_X, norm_zero]; exact hρ0⟩

variable [CompleteSpace P]

lemma norm_coeff_comp_sub_le {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (δ m))
    (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ρ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (J : Fin j →₀ ℕ) :
    ‖coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ f - f)‖ ≤ ρ * Desingularization.NonarchimedeanAnalysis.supNorm f := by
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ δ := isAdmissibleSubst_of_supNorm_sub_X_le hδ hd
  have hX : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := isAdmissibleSubst_X hρ0
  have e : Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ f - f = Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ f - Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => X m) f := by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]
  rw [e, map_sub, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp,
    ← (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst hA hρ0 hρ1 hf J).tsum_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst hX hρ0 hρ1 hf J)]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg hρ0 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)) fun I => ?_
  rw [← mul_sub, ← map_sub, norm_mul, mul_comm ρ]
  obtain ⟨h1, h2, -, h4, -⟩ := supNorm_monomialSubst_sub_X_le_and_bounded hρ0 hδ hd I
  exact mul_le_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I) ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub h2 h4) J).trans h1) (norm_nonneg _)
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)

lemma supNorm_comp_sub_self_le {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (δ m))
    (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ρ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ f - f) ≤ ρ * Desingularization.NonarchimedeanAnalysis.supNorm f :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (mul_nonneg hρ0 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)) (norm_coeff_comp_sub_le hρ0 hρ1 hδ hd hf)

end

end Desingularization.LogResolution.FiberSystems.DeckSetTranslation
