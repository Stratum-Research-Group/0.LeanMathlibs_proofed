import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.RootSetDecomposition
open scoped NNReal Topology
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime] {a : Fin j} {π : P}

lemma coeff_termSeries_sub_le (hπ : ‖π‖ ≤ 1) {G : Fin p → series j P} (hG : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (G m)) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ m, supNorm (G m) ≤ M) (K : Fin j →₀ ℕ) :
    ‖coeff K (term p a (artinSchreier p a π) G - term p a (artinSchreier p a 0) G)‖ ≤ ‖π‖ ^ (p - 1) * M := by
  classical
  have hε0 : 0 ≤ ‖π‖ ^ (p - 1) := pow_nonneg (norm_nonneg _) _
  rw [term, term, ← Finset.sum_sub_distrib, map_sum]
  refine norm_sum_le_sup _ _ (mul_nonneg hε0 hM0) fun m _ => ?_
  rw [← sub_mul]
  have h1 : ∀ I, ‖coeff I (comparison (artinSchreier p a π) (G m) - comparison (artinSchreier p a 0) (G m))‖ ≤ ‖π‖ ^ (p - 1) * M :=
    fun I => (closure_comp hε0 (isAdmissible_aeval p hp.out.one_lt.le a hπ) (isAdmissible_rootSet_zero (p := p) (a := a))
      (fun m' => closure_rootSet (p := p) (a := a) m') (hG m) I).trans
      (mul_le_mul_of_nonneg_left (hM m) hε0)
  simpa using norm_coeff_mul_le (mul_nonneg hε0 hM0) zero_le_one h1 (isIntegral_pow (isIntegral_X a) _) K

lemma epsilon_lt_one (hπ : ‖π‖ < 1) : ‖π‖ ^ (p - 1) < 1 :=
  pow_lt_one₀ (norm_nonneg _) hπ (by have := hp.out.two_le; omega)

theorem supNorm_le_termSeries (hπ : ‖π‖ < 1) {G : Fin p → series j P} (hG : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (G m)) (m : Fin p) :
    supNorm (G m) ≤ supNorm (term p a (artinSchreier p a π) G) := by
  set M := supNorm (term p a (artinSchreier p a 0) G)
  have hM : ∀ m, supNorm (G m) ≤ M := fun m => supNorm_le_termSeries_zero hG m
  have hM0 : 0 ≤ M := supNorm_nonneg _
  have hA : IsAdmissible 0 (artinSchreier p a π) := isAdmissible_aeval p hp.out.one_lt.le a hπ.le
  have hb1 := hasBoundedCoeffs_termSeries (a := a) hA hG
  have hb0 := hasBoundedCoeffs_termSeries (a := a) (isAdmissible_rootSet_zero (p := p) (a := a)) hG
  have hd : supNorm (term p a (artinSchreier p a π) G - term p a (artinSchreier p a 0) G) ≤ ‖π‖ ^ (p - 1) * M :=
    supNorm_le (mul_nonneg (pow_nonneg (norm_nonneg _) _) hM0) (coeff_termSeries_sub_le hπ.le hG hM0 hM)
  have e : term p a (artinSchreier p a 0) G =
      term p a (artinSchreier p a π) G - (term p a (artinSchreier p a π) G - term p a (artinSchreier p a 0) G) := by
    ring
  have h2 : M ≤ max (supNorm (term p a (artinSchreier p a π) G)) (‖π‖ ^ (p - 1) * M) := by
    calc M = supNorm (term p a (artinSchreier p a π) G - (term p a (artinSchreier p a π) G - term p a (artinSchreier p a 0) G)) := by
            rw [← e]
      _ ≤ _ := (supNorm_sub_le hb1 (hasBoundedCoeffs_sub hb1 hb0)).trans (max_le_max le_rfl hd)
  refine (hM m).trans ?_
  rcases le_max_iff.1 h2 with h | h
  · exact h
  · have : M ≤ 0 := by
      have h3 := epsilon_lt_one (p := p) hπ
      nlinarith
    exact this.trans (supNorm_nonneg _)

lemma termSeries_add {τ : Fin j → series j P} (hτ : IsAdmissible 0 τ) {G H : Fin p → series j P} (hG : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (G m))
    (hH : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (H m)) : term p a τ (G + H) = term p a τ G + term p a τ H := by
  simp only [term, Pi.add_apply, comp_add hτ le_rfl zero_lt_one (hG _) (hH _), add_mul,
    Finset.sum_add_distrib]

lemma termSeries_neg {τ : Fin j → series j P} (hτ : IsAdmissible 0 τ) {G : Fin p → series j P} (hG : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (G m)) :
    term p a τ (-G) = -term p a τ G := by
  have h0 : term p a τ (G + -G) = 0 := by
    simp [term, comp_zero]
  rw [termSeries_add (H := -G) hτ hG (fun m => hasBoundedCoeffs_neg (hG m))] at h0
  exact (neg_eq_of_add_eq_zero_right h0).symm

lemma termSeries_sub {τ : Fin j → series j P} (hτ : IsAdmissible 0 τ) {G H : Fin p → series j P} (hG : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (G m))
    (hH : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (H m)) : term p a τ (G - H) = term p a τ G - term p a τ H := by
  rw [sub_eq_add_neg, termSeries_add (H := -H) hτ hG (fun m => hasBoundedCoeffs_neg (hH m)), termSeries_neg hτ hH,
    ← sub_eq_add_neg]

lemma termSeries_zero {τ : Fin j → series j P} : term p a τ (0 : Fin p → series j P) = 0 := by
  simp [term, comp_zero]

lemma summable_geometric {t : ℕ → P} {ε S : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1)
    (h : ∀ n, ‖t n‖ ≤ ε ^ n * S) : Summable t := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  apply squeeze_zero_norm h
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hε0 hε).mul_const S

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime] {a : Fin j} {π : P}

theorem exists_termSeries (hπ : ‖π‖ < 1) {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded f) :
    ∃ G : Fin p → series j P, (∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (G m)) ∧ term p a (artinSchreier p a π) G = f := by
  classical
  set ε : ℝ := ‖π‖ ^ (p - 1) with hεdef
  have hε0 : 0 ≤ ε := pow_nonneg (norm_nonneg _) _
  have hε1 : ε < 1 := epsilon_lt_one hπ
  have hA : IsAdmissible 0 (artinSchreier p a π) := isAdmissible_aeval p hp.out.one_lt.le a hπ.le
  have hA0 : IsAdmissible 0 (artinSchreier p a (0 : P)) := isAdmissible_rootSet_zero (p := p) (a := a)
  set S := supNorm f with hSdef
  have hS0 : 0 ≤ S := supNorm_nonneg f
  set T : series j P → series j P := fun g => g - term p a (artinSchreier p a π) (baseGroup p a g) with hT
  set fs : ℕ → series j P := fun n => T^[n] f with hfs
  have fs_succ : ∀ n, fs (n + 1) = fs n - term p a (artinSchreier p a π) (baseGroup p a (fs n)) := fun n =>
    Function.iterate_succ_apply' T n f
  have fs_bd : ∀ n, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (fs n) ∧ supNorm (fs n) ≤ ε ^ n * S := by
    intro n
    induction n with
    | zero => exact ⟨hf, by simp [hfs, hSdef]⟩
    | succ n ih =>
      obtain ⟨hb, hs⟩ := ih
      have hG := hasBoundedCoeffs_baseSeries (a := a) (p := p) hb
      have e : fs (n + 1) =
          -(term p a (artinSchreier p a π) (baseGroup p a (fs n)) - term p a (artinSchreier p a 0) (baseGroup p a (fs n))) := by
        rw [fs_succ]; nth_rewrite 1 [← termSeries_zero_baseSeries (p := p) (a := a) (fs n)]; ring
      refine ⟨by rw [e]; exact hasBoundedCoeffs_neg (hasBoundedCoeffs_sub (hasBoundedCoeffs_termSeries hA hG) (hasBoundedCoeffs_termSeries hA0 hG)), ?_⟩
      refine supNorm_le (by positivity) fun K => ?_
      rw [e, map_neg, norm_neg]
      refine (coeff_termSeries_sub_le hπ.le hG (supNorm_nonneg _) (supNorm_baseSeries_le hb) K).trans ?_
      calc ε * supNorm (fs n) ≤ ε * (ε ^ n * S) := mul_le_mul_of_nonneg_left hs hε0
        _ = ε ^ (n + 1) * S := by ring
  have Gs_bd : ∀ n m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (baseGroup p a (fs n) m) ∧ ∀ J, ‖coeff J (baseGroup p a (fs n) m)‖ ≤ ε ^ n * S :=
    fun n m => ⟨hasBoundedCoeffs_baseSeries (fs_bd n).1 m, fun J =>
      (norm_coeff_le_supNorm (hasBoundedCoeffs_baseSeries (fs_bd n).1 m) J).trans ((supNorm_baseSeries_le (fs_bd n).1 m).trans (fs_bd n).2)⟩
  have hsum : ∀ m J, Summable fun n => coeff J (baseGroup p a (fs n) m) := fun m J =>
    summable_geometric hε0 hε1 fun n => (Gs_bd n m).2 J
  set G : Fin p → series j P := fun m => fun J => ∑' n, coeff J (baseGroup p a (fs n) m) with hGdef
  have coeff_G : ∀ m J, coeff J (G m) = ∑' n, coeff J (baseGroup p a (fs n) m) := fun _ _ => rfl
  have hpow : ∀ n, ε ^ n * S ≤ S := fun n => mul_le_of_le_one_left hS0 (pow_le_one₀ hε0 hε1.le)
  have hGb : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (G m) := fun m => ⟨S, fun J => by
    rw [coeff_G]; exact norm_tsum_le_of_le hS0 fun n => ((Gs_bd n m).2 J).trans (hpow n)⟩
  set SN : ℕ → Fin p → series j P := fun N m => ∑ n ∈ Finset.range N, baseGroup p a (fs n) m with hSN
  have SN_bd : ∀ N m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (SN N m) := fun N m => hasBoundedCoeffs_sum _ _ fun n _ => (Gs_bd n m).1
  have tail : ∀ N m J, ‖coeff J (G m - SN N m)‖ ≤ ε ^ N * S := by
    intro N m J
    rw [map_sub, map_sum, coeff_G, ← (hsum m J).sum_add_tsum_nat_add N, add_sub_cancel_left]
    refine norm_tsum_le_of_le (by positivity) fun n => ((Gs_bd (n + N) m).2 J).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hε0 hε1.le (by omega)) hS0
  have TSN : ∀ N, term p a (artinSchreier p a π) (SN N) = f - fs N := by
    intro N
    induction N with
    | zero =>
      have : SN 0 = 0 := by funext m; simp [hSN]
      rw [this, termSeries_zero]; simp [hfs]
    | succ N ih =>
      have : SN (N + 1) = SN N + baseGroup p a (fs N) := by
        funext m; simp [hSN, Finset.sum_range_succ]
      rw [this, termSeries_add hA (SN_bd N) (Gs_bd N · |>.1), ih, fs_succ]; ring
  refine ⟨G, hGb, ?_⟩
  have key : ∀ N K, ‖coeff K (term p a (artinSchreier p a π) G - f)‖ ≤ S * ε ^ N := by
    intro N K
    have hdiff : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (G m - SN N m) := fun m => hasBoundedCoeffs_sub (hGb m) (SN_bd N m)
    have e : term p a (artinSchreier p a π) G - f = term p a (artinSchreier p a π) (G - SN N) - fs N := by
      rw [termSeries_sub hA hGb (SN_bd N), TSN]; ring
    rw [e, map_sub]
    have h1 : supNorm (term p a (artinSchreier p a π) (G - SN N)) ≤ ε ^ N * S :=
      supNorm_termSeries_le hA hdiff (by positivity) fun m => supNorm_le (by positivity) (tail N m)
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [mul_comm]; exact (norm_coeff_le_supNorm (hasBoundedCoeffs_termSeries hA hdiff) K).trans h1
    · rw [norm_neg, mul_comm]; exact (norm_coeff_le_supNorm (fs_bd N).1 K).trans (fs_bd N).2
  refine sub_eq_zero.1 (MvPowerSeries.ext fun K => ?_)
  rw [map_zero]
  exact eq_zero_of_norm_le_pow hε0 hε1 fun N => key N K

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData
