import Desingularization.LogResolution.IsometricExtensions.ArtinSchreierResidueComponent
open scoped NNReal Topology
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Filter

universe u
namespace Desingularization.LogResolution.FiberSystems.ArtinSchreierTower

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime] {a : Fin j} {π : P}

lemma norm_coeff_sumCompMulXPow_sub_le (hπ : ‖π‖ ≤ 1) {G : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hG : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G m)) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (G m) ≤ M) (K : Fin j →₀ ℕ) :
    ‖coeff K (sumCompMulXPow p a (artinSchreierSubst p a π) G - sumCompMulXPow p a (artinSchreierSubst p a 0) G)‖ ≤ ‖π‖ ^ (p - 1) * M := by
  classical
  have hε0 : 0 ≤ ‖π‖ ^ (p - 1) := pow_nonneg (norm_nonneg _) _
  rw [sumCompMulXPow, sumCompMulXPow, ← Finset.sum_sub_distrib, map_sum]
  refine norm_sum_le_of_forall_norm_le _ _ (mul_nonneg hε0 hM0) fun m _ => ?_
  rw [← sub_mul]
  have h1 : ∀ I, ‖coeff I (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (G m) - Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a 0) (G m))‖ ≤ ‖π‖ ^ (p - 1) * M :=
    fun I => (norm_coeff_comp_sub_le_of_coeffClose hε0 (isAdmissibleSubst_artinSchreierSubst p hp.out.one_lt.le a hπ) (isAdmissibleSubst_artinSchreierSubst_zero (p := p) (a := a))
      (fun m' => coeffClose_artinSchreierSubst (p := p) (a := a) m') (hG m) I).trans
      (mul_le_mul_of_nonneg_left (hM m) hε0)
  simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le (mul_nonneg hε0 hM0) zero_le_one h1 (hasIntegralCoeffs_pow (hasIntegralCoeffs_X a) _) K

lemma norm_pow_pred_lt_one (hπ : ‖π‖ < 1) : ‖π‖ ^ (p - 1) < 1 :=
  pow_lt_one₀ (norm_nonneg _) hπ (by have := hp.out.two_le; omega)

theorem supNorm_le_supNorm_sumCompMulXPow (hπ : ‖π‖ < 1) {G : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hG : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G m)) (m : Fin p) :
    Desingularization.NonarchimedeanAnalysis.supNorm (G m) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (sumCompMulXPow p a (artinSchreierSubst p a π) G) := by
  set M := Desingularization.NonarchimedeanAnalysis.supNorm (sumCompMulXPow p a (artinSchreierSubst p a 0) G)
  have hM : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (G m) ≤ M := fun m => supNorm_le_supNorm_sumCompMulXPow_artinSchreierSubst_zero hG m
  have hM0 : 0 ≤ M := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (artinSchreierSubst p a π) := isAdmissibleSubst_artinSchreierSubst p hp.out.one_lt.le a hπ.le
  have hb1 := hasBoundedCoeffs_sumCompMulXPow (a := a) hA hG
  have hb0 := hasBoundedCoeffs_sumCompMulXPow (a := a) (isAdmissibleSubst_artinSchreierSubst_zero (p := p) (a := a)) hG
  have hd : Desingularization.NonarchimedeanAnalysis.supNorm (sumCompMulXPow p a (artinSchreierSubst p a π) G - sumCompMulXPow p a (artinSchreierSubst p a 0) G) ≤ ‖π‖ ^ (p - 1) * M :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (mul_nonneg (pow_nonneg (norm_nonneg _) _) hM0) (norm_coeff_sumCompMulXPow_sub_le hπ.le hG hM0 hM)
  have e : sumCompMulXPow p a (artinSchreierSubst p a 0) G
      = sumCompMulXPow p a (artinSchreierSubst p a π) G - (sumCompMulXPow p a (artinSchreierSubst p a π) G - sumCompMulXPow p a (artinSchreierSubst p a 0) G) := by
    ring
  have h2 : M ≤ max (Desingularization.NonarchimedeanAnalysis.supNorm (sumCompMulXPow p a (artinSchreierSubst p a π) G)) (‖π‖ ^ (p - 1) * M) := by
    calc M = Desingularization.NonarchimedeanAnalysis.supNorm (sumCompMulXPow p a (artinSchreierSubst p a π) G - (sumCompMulXPow p a (artinSchreierSubst p a π) G - sumCompMulXPow p a (artinSchreierSubst p a 0) G)) := by
            rw [← e]
      _ ≤ _ := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_sub_le hb1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hb1 hb0)).trans (max_le_max le_rfl hd)
  refine (hM m).trans ?_
  rcases le_max_iff.1 h2 with h | h
  · exact h
  · have : M ≤ 0 := by
      have h3 := norm_pow_pred_lt_one (p := p) hπ
      nlinarith
    exact this.trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)

lemma sumCompMulXPow_add {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 τ) {G H : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hG : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G m))
    (hH : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (H m)) : sumCompMulXPow p a τ (G + H) = sumCompMulXPow p a τ G + sumCompMulXPow p a τ H := by
  simp only [sumCompMulXPow, Pi.add_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ le_rfl zero_lt_one (hG _) (hH _), add_mul,
    Finset.sum_add_distrib]

lemma sumCompMulXPow_neg {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 τ) {G : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hG : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G m)) :
    sumCompMulXPow p a τ (-G) = -sumCompMulXPow p a τ G := by
  have h0 : sumCompMulXPow p a τ (G + -G) = 0 := by
    simp [sumCompMulXPow, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero]
  rw [sumCompMulXPow_add (H := -G) hτ hG (fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_neg (hG m))] at h0
  exact (neg_eq_of_add_eq_zero_right h0).symm

lemma sumCompMulXPow_sub {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 τ) {G H : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hG : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G m))
    (hH : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (H m)) : sumCompMulXPow p a τ (G - H) = sumCompMulXPow p a τ G - sumCompMulXPow p a τ H := by
  rw [sub_eq_add_neg, sumCompMulXPow_add (H := -H) hτ hG (fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_neg (hH m)), sumCompMulXPow_neg hτ hH,
    ← sub_eq_add_neg]

lemma sumCompMulXPow_zero {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} : sumCompMulXPow p a τ (0 : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
  simp [sumCompMulXPow, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero]

lemma summable_of_norm_le_geometric {t : ℕ → P} {ε S : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1)
    (h : ∀ n, ‖t n‖ ≤ ε ^ n * S) : Summable t := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  apply squeeze_zero_norm h
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hε0 hε).mul_const S

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime] {a : Fin j} {π : P}

theorem exists_sumCompMulXPow_eq (hπ : ‖π‖ < 1) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    ∃ G : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G m)) ∧ sumCompMulXPow p a (artinSchreierSubst p a π) G = f := by
  classical
  set ε : ℝ := ‖π‖ ^ (p - 1) with hεdef
  have hε0 : 0 ≤ ε := pow_nonneg (norm_nonneg _) _
  have hε1 : ε < 1 := norm_pow_pred_lt_one hπ
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (artinSchreierSubst p a π) := isAdmissibleSubst_artinSchreierSubst p hp.out.one_lt.le a hπ.le
  have hA0 : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (artinSchreierSubst p a (0 : P)) := isAdmissibleSubst_artinSchreierSubst_zero (p := p) (a := a)
  set S := Desingularization.NonarchimedeanAnalysis.supNorm f with hSdef
  have hS0 : 0 ≤ S := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f
  set T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun g => g - sumCompMulXPow p a (artinSchreierSubst p a π) (residueComponent p a g) with hT
  set fs : ℕ → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun n => T^[n] f with hfs
  have fs_succ : ∀ n, fs (n + 1) = fs n - sumCompMulXPow p a (artinSchreierSubst p a π) (residueComponent p a (fs n)) := fun n =>
    Function.iterate_succ_apply' T n f
  have fs_bd : ∀ n, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (fs n) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (fs n) ≤ ε ^ n * S := by
    intro n
    induction n with
    | zero => exact ⟨hf, by simp [hfs, hSdef]⟩
    | succ n ih =>
      obtain ⟨hb, hs⟩ := ih
      have hG := hasBoundedCoeffs_residueComponent (a := a) (p := p) hb
      have e : fs (n + 1)
          = -(sumCompMulXPow p a (artinSchreierSubst p a π) (residueComponent p a (fs n)) - sumCompMulXPow p a (artinSchreierSubst p a 0) (residueComponent p a (fs n))) := by
        rw [fs_succ]; nth_rewrite 1 [← sumCompMulXPow_artinSchreierSubst_zero_residueComponent (p := p) (a := a) (fs n)]; ring
      refine ⟨by rw [e]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_neg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hasBoundedCoeffs_sumCompMulXPow hA hG) (hasBoundedCoeffs_sumCompMulXPow hA0 hG)), ?_⟩
      refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (by positivity) fun K => ?_
      rw [e, map_neg, norm_neg]
      refine (norm_coeff_sumCompMulXPow_sub_le hπ.le hG (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (supNorm_residueComponent_le hb) K).trans ?_
      calc ε * Desingularization.NonarchimedeanAnalysis.supNorm (fs n) ≤ ε * (ε ^ n * S) := mul_le_mul_of_nonneg_left hs hε0
        _ = ε ^ (n + 1) * S := by ring
  have Gs_bd : ∀ n m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (residueComponent p a (fs n) m) ∧ ∀ J, ‖coeff J (residueComponent p a (fs n) m)‖ ≤ ε ^ n * S :=
    fun n m => ⟨hasBoundedCoeffs_residueComponent (fs_bd n).1 m, fun J =>
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_residueComponent (fs_bd n).1 m) J).trans ((supNorm_residueComponent_le (fs_bd n).1 m).trans (fs_bd n).2)⟩
  have hsum : ∀ m J, Summable fun n => coeff J (residueComponent p a (fs n) m) := fun m J =>
    summable_of_norm_le_geometric hε0 hε1 fun n => (Gs_bd n m).2 J
  set G : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => fun J => ∑' n, coeff J (residueComponent p a (fs n) m) with hGdef
  have coeff_G : ∀ m J, coeff J (G m) = ∑' n, coeff J (residueComponent p a (fs n) m) := fun _ _ => rfl
  have hpow : ∀ n, ε ^ n * S ≤ S := fun n => mul_le_of_le_one_left hS0 (pow_le_one₀ hε0 hε1.le)
  have hGb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G m) := fun m => ⟨S, fun J => by
    rw [coeff_G]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hS0 fun n => ((Gs_bd n m).2 J).trans (hpow n)⟩
  set SN : ℕ → Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun N m => ∑ n ∈ Finset.range N, residueComponent p a (fs n) m with hSN
  have SN_bd : ∀ N m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (SN N m) := fun N m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun n _ => (Gs_bd n m).1
  have tail : ∀ N m J, ‖coeff J (G m - SN N m)‖ ≤ ε ^ N * S := by
    intro N m J
    rw [map_sub, map_sum, coeff_G, ← (hsum m J).sum_add_tsum_nat_add N, add_sub_cancel_left]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (by positivity) fun n => ((Gs_bd (n + N) m).2 J).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hε0 hε1.le (by omega)) hS0
  have TSN : ∀ N, sumCompMulXPow p a (artinSchreierSubst p a π) (SN N) = f - fs N := by
    intro N
    induction N with
    | zero =>
      have : SN 0 = 0 := by funext m; simp [hSN]
      rw [this, sumCompMulXPow_zero]; simp [hfs]
    | succ N ih =>
      have : SN (N + 1) = SN N + residueComponent p a (fs N) := by funext m; simp [hSN, Finset.sum_range_succ]
      rw [this, sumCompMulXPow_add hA (SN_bd N) (Gs_bd N · |>.1), ih, fs_succ]; ring
  refine ⟨G, hGb, ?_⟩
  have key : ∀ N K, ‖coeff K (sumCompMulXPow p a (artinSchreierSubst p a π) G - f)‖ ≤ S * ε ^ N := by
    intro N K
    have hdiff : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G m - SN N m) := fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hGb m) (SN_bd N m)
    have e : sumCompMulXPow p a (artinSchreierSubst p a π) G - f = sumCompMulXPow p a (artinSchreierSubst p a π) (G - SN N) - fs N := by
      rw [sumCompMulXPow_sub hA hGb (SN_bd N), TSN]; ring
    rw [e, map_sub]
    have h1 : Desingularization.NonarchimedeanAnalysis.supNorm (sumCompMulXPow p a (artinSchreierSubst p a π) (G - SN N)) ≤ ε ^ N * S :=
      supNorm_sumCompMulXPow_le hA hdiff (by positivity) fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (by positivity) (tail N m)
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [mul_comm]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_sumCompMulXPow hA hdiff) K).trans h1
    · rw [norm_neg, mul_comm]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (fs_bd N).1 K).trans (fs_bd N).2
  refine sub_eq_zero.1 (MvPowerSeries.ext fun K => ?_)
  rw [map_zero]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_norm_le_mul_pow hε0 hε1 fun N => key N K

end

end Desingularization.LogResolution.FiberSystems.ArtinSchreierTower
