import LargeCharacteristic.Gauge

noncomputable section

namespace LargeCharacteristic

open MvPowerSeries
open scoped ENNReal

private theorem gaugeFacts_kappa_le_one (n : ℕ) : gaugeKappa n ≤ 1 := by
  unfold gaugeKappa
  have : (1 / 6 : ℝ) ^ (n - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

private theorem gaugeFacts_kappa_anti {a b : ℕ} (h : a ≤ b) : gaugeKappa b ≤ gaugeKappa a := by
  unfold gaugeKappa
  have : (1 / 6 : ℝ) ^ (b - 1) ≤ (1 / 6) ^ (a - 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

private theorem gaugeFacts_Bstar_nonneg (m : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ gaugeBstar m ρ := by
  unfold gaugeBstar
  refine div_nonneg (mul_nonneg ?_ hρ) (gaugeKappa_pos _).le
  unfold gaugeC0
  positivity

private theorem gaugeFacts_Bstar_mono {m m' : ℕ} (hm : m ≤ m') {ρ ρ' : ℝ} (hρ : 0 ≤ ρ)
    (hρρ : ρ ≤ ρ') : gaugeBstar m ρ ≤ gaugeBstar m' ρ' := by
  unfold gaugeBstar
  have hk' := gaugeKappa_pos (m' - 1)
  have hkk := gaugeFacts_kappa_anti (show m - 1 ≤ m' - 1 by omega)
  have hmm : (m : ℝ) ≤ m' := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hC : (0 : ℝ) < 2 * gaugeC0 + 3 := by unfold gaugeC0; norm_num
  have hprod : (m : ℝ) * ρ ≤ m' * ρ' := mul_le_mul hmm hρρ hρ (hm0.trans hmm)
  have hprod0 : (0 : ℝ) ≤ m' * ρ' := mul_nonneg (hm0.trans hmm) (hρ.trans hρρ)
  have hnum : 2 * (m : ℝ) * (2 * gaugeC0 + 3) * ρ ≤ 2 * m' * (2 * gaugeC0 + 3) * ρ' := by
    nlinarith
  have hnum0 : 0 ≤ 2 * (m' : ℝ) * (2 * gaugeC0 + 3) * ρ' := by nlinarith
  calc 2 * (m : ℝ) * (2 * gaugeC0 + 3) * ρ / gaugeKappa (m - 1)
      ≤ 2 * m' * (2 * gaugeC0 + 3) * ρ' / gaugeKappa (m - 1) :=
        div_le_div_of_nonneg_right hnum (gaugeKappa_pos _).le
    _ ≤ 2 * m' * (2 * gaugeC0 + 3) * ρ' / gaugeKappa (m' - 1) :=
        div_le_div_of_nonneg_left hnum0 hk' hkk

private theorem gaugeFacts_Ln_pos (m : ℕ) : 0 < gaugeLn m := by
  unfold gaugeLn gaugeL
  positivity

private theorem gaugeFacts_Ln_mono {m m' : ℕ} (hm : m ≤ m') : gaugeLn m ≤ gaugeLn m' := by
  unfold gaugeLn gaugeL
  have : (2 * 100 : ℝ) ^ (m ^ 2) ≤ (2 * 100) ^ (m' ^ 2) :=
    pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left hm 2)
  linarith

private theorem gaugeFacts_M_nonneg (m : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ gaugeM m ρ := by
  unfold gaugeM
  exact mul_nonneg (mul_nonneg (by positivity) (gaugeFacts_Ln_pos m).le)
    (gaugeFacts_Bstar_nonneg m hρ)

private theorem gaugeFacts_M_mono {m m' : ℕ} (hm : m ≤ m') {ρ ρ' : ℝ} (hρ : 0 ≤ ρ)
    (hρρ : ρ ≤ ρ') : gaugeM m ρ ≤ gaugeM m' ρ' := by
  unfold gaugeM
  have hmm : (m : ℝ) ≤ m' := by exact_mod_cast hm
  have hB := gaugeFacts_Bstar_mono hm hρ hρρ
  have hB0 := gaugeFacts_Bstar_nonneg m hρ
  have hL := gaugeFacts_Ln_mono hm
  have hL0 := (gaugeFacts_Ln_pos m).le
  have h1 : (10 : ℝ) ^ 5 * m ≤ 10 ^ 5 * m' := by nlinarith
  have h10 : (0 : ℝ) ≤ 10 ^ 5 * m := by positivity
  exact mul_le_mul (mul_le_mul h1 hL hL0 (h10.trans h1)) hB hB0
    (mul_nonneg (h10.trans h1) (hL0.trans hL))

private theorem gaugeFacts_one_le_M {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ : 1 ≤ ρ) : 1 ≤ gaugeM n ρ := by
  have hk := gaugeKappa_pos (n - 1)
  have hk1 := gaugeFacts_kappa_le_one (n - 1)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnρ : (1 : ℝ) ≤ n * ρ := one_le_mul_of_one_le_of_one_le hn' hρ
  have hB : 1 ≤ gaugeBstar n ρ := by
    unfold gaugeBstar gaugeC0
    rw [le_div_iff₀ hk]
    nlinarith
  have hL : 1 ≤ gaugeLn n := by
    unfold gaugeLn gaugeL
    have : (1 : ℝ) ≤ (2 * 100) ^ (n ^ 2) := one_le_pow₀ (by norm_num)
    nlinarith
  unfold gaugeM
  have h5 : (1 : ℝ) ≤ 10 ^ 5 := by norm_num
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h5 hn') hL) hB

private theorem gaugeFacts_sum_lt : ∀ (n : ℕ) (c : Fin n → ℝ) (p : ℕ), (∀ j, 0 < c j) →
    Antitone c → ConditionG n c p → ∀ t : Fin n, (∑ j, if t < j then c j else 0) < c t
  | 0, _, _, _, _, _, t => t.elim0
  | 1, c, _, hpos, _, _, t => by
      have h : ∀ j : Fin 1, ¬ t < j := fun j => by rw [Subsingleton.elim t j]; exact lt_irrefl j
      simp only [h, if_false, Finset.sum_const_zero]
      exact hpos t
  | n + 2, c, p, hpos, hanti, hG, t => by
      obtain ⟨hG', hratio, -⟩ := hG
      have ih := gaugeFacts_sum_lt (n + 1) (Fin.tail c) p (fun j => hpos _)
        (fun a b h => hanti (Fin.succ_le_succ_iff.2 h)) hG'
      have hρ : 1 ≤ c 1 / c (Fin.last (n + 1)) := by
        rw [one_le_div (hpos _)]
        exact hanti (Fin.le_last 1)
      have hM := gaugeFacts_one_le_M (show 1 ≤ n + 2 by omega) hρ
      have h8 : (16 : ℝ) ≤ 8 * ((n + 2 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      have h2 : 2 * c 1 ≤ c 0 := by
        have : (2 : ℝ) ≤ c 0 / c 1 := by nlinarith
        rwa [le_div_iff₀ (hpos 1)] at this
      rw [Fin.sum_univ_succ]
      rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨t', rfl⟩
      · have h0 := ih 0
        rw [Fin.sum_univ_succ] at h0
        simp only [Fin.tail, lt_irrefl, if_false, zero_add, Fin.succ_pos, if_true,
          Fin.succ_zero_eq_one] at h0
        simp only [lt_irrefl, if_false, zero_add, Fin.succ_pos, if_true]
        rw [Fin.sum_univ_succ]
        simp only [Fin.succ_zero_eq_one]
        linarith
      · simp only [Fin.succ_lt_succ_iff, Fin.not_lt_zero, if_false, zero_add]
        exact ih t'

private theorem gaugeFacts_castLE : ∀ (n N : ℕ) (c : Fin N → ℝ) (h : n ≤ N) (p : ℕ),
    (∀ j, 0 < c j) → Antitone c → ConditionG N c p →
      ConditionG n (fun j => c (Fin.castLE h j)) p
  | 0, _, _, _, _, _, _, _ => trivial
  | 1, _, _, _, _, _, _, _ => trivial
  | n + 2, N, c, h, p, hpos, hanti, hG => by
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 2 := ⟨N - 2, by omega⟩
      obtain ⟨hG', hratio, hp⟩ := hG
      have h' : n + 1 ≤ N' + 1 := by omega
      have e0 : (Fin.castLE h 0 : Fin (N' + 2)) = 0 := Fin.ext (by simp)
      have e1 : (Fin.castLE h 1 : Fin (N' + 2)) = 1 := Fin.ext (by simp)
      have hρ : c 1 / c (Fin.castLE h (Fin.last (n + 1))) ≤ c 1 / c (Fin.last (N' + 1)) :=
        div_le_div_of_nonneg_left (hpos 1).le (hpos _) (hanti (Fin.le_last _))
      have hρ0 : 0 ≤ c 1 / c (Fin.castLE h (Fin.last (n + 1))) :=
        div_nonneg (hpos 1).le (hpos _).le
      have hnN : ((n + 2 : ℕ) : ℝ) ≤ ((N' + 2 : ℕ) : ℝ) := by exact_mod_cast h
      refine ⟨gaugeFacts_castLE (n + 1) (N' + 1) (Fin.tail c) h' p (fun j => hpos _)
        (fun a b hab => hanti (Fin.succ_le_succ_iff.2 hab)) hG', ?_, ?_⟩
      · show 8 * ((n + 2 : ℕ) : ℝ) * gaugeM (n + 2)
            (c (Fin.castLE h 1) / c (Fin.castLE h (Fin.last (n + 1)))) ≤
            c (Fin.castLE h 0) / c (Fin.castLE h 1)
        rw [e0, e1]
        refine le_trans ?_ hratio
        exact mul_le_mul (by linarith) (gaugeFacts_M_mono h hρ0 hρ) (gaugeFacts_M_nonneg _ hρ0)
          (by positivity)
      · show gaugeBstar (n + 2) (c (Fin.castLE h 1) / c (Fin.castLE h (Fin.last (n + 1)))) ≤ p
        rw [e1]
        exact (gaugeFacts_Bstar_mono h hρ0 hρ).trans hp

private theorem gaugeFacts_sum_indicator {N : ℕ} {σ : Type*} [Fintype σ] [DecidableEq (Fin N)]
    (c : Fin N → ℝ) (w : σ → ℝ) (κ : σ ↪ Fin N) :
    ∑ j, c j * (∑ s, if κ s = j then w s else 0) = ∑ s, c (κ s) * w s := by
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_ite_eq]
  simp [mul_comm]

private theorem gaugeFacts_exists_notMem_span {n : ℕ} (v : Fin n → ℝ) (A : ℝ) :
    ∃ x, A < x ∧ x ∉ Submodule.span ℚ (Set.range v) := by
  by_contra hcon
  push Not at hcon
  have hc : ((Submodule.span ℚ (Set.range v) : Submodule ℚ ℝ) : Set ℝ).Countable := by
    have : Countable (Submodule.span ℚ (Set.range v)) := inferInstance
    exact Set.countable_coe_iff.mp this
  have hI : (Set.Ioi A).Countable := hc.mono fun x hx => hcon x hx
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioi_real] at hI
  exact absurd hI (not_le.2 Cardinal.aleph0_lt_continuum)

private theorem gaugeFacts_exists : ∀ n : ℕ, ∃ c : Fin (n + 1) → ℝ, StrictAnti c ∧
    (∀ j, 0 < c j) ∧ LinearIndependent ℚ c ∧ ∃ p₀ : ℕ, ∀ p, p₀ ≤ p → ConditionG (n + 1) c p
  | 0 => by
      refine ⟨fun _ => 1, ?_, fun _ => one_pos, ?_, 0, fun _ _ => trivial⟩
      · intro a b h
        exact absurd (Fin.ext (by have := a.isLt; have := b.isLt; omega)) h.ne
      · show LinearIndependent ℚ (fun _ : Fin 1 => (1 : ℝ))
        rw [linearIndependent_unique_iff]
        exact one_ne_zero
  | n + 1 => by
      obtain ⟨c', hanti, hpos, hli, p₀, hp₀⟩ := gaugeFacts_exists n
      obtain ⟨x, hx, hxs⟩ := gaugeFacts_exists_notMem_span c'
        (max (c' 0) (8 * ((n + 2 : ℕ) : ℝ) * gaugeM (n + 2) (c' 0 / c' (Fin.last n)) * c' 0))
      have hx0 : c' 0 < x := lt_of_le_of_lt (le_max_left _ _) hx
      have hx1 : 8 * ((n + 2 : ℕ) : ℝ) * gaugeM (n + 2) (c' 0 / c' (Fin.last n)) * c' 0 < x :=
        lt_of_le_of_lt (le_max_right _ _) hx
      have e1 : (Fin.cons x c' : Fin (n + 2) → ℝ) 1 = c' 0 := by
        rw [← Fin.succ_zero_eq_one, Fin.cons_succ]
      have eL : (Fin.cons x c' : Fin (n + 2) → ℝ) (Fin.last (n + 1)) = c' (Fin.last n) := by
        rw [← Fin.succ_last, Fin.cons_succ]
      refine ⟨Fin.cons x c', ?_, ?_, ?_, max p₀ ⌈gaugeBstar (n + 2) (c' 0 / c' (Fin.last n))⌉₊, ?_⟩
      · exact strictAnti_vecCons.2 ⟨hx0, hanti⟩
      · intro j
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · simpa using (hpos 0).trans hx0
        · simpa using hpos j'
      · exact linearIndependent_finCons.2 ⟨hli, hxs⟩
      · intro p hp
        refine ⟨?_, ?_, ?_⟩
        · simp only [Fin.tail_cons]
          exact hp₀ p (le_of_max_le_left hp)
        · rw [e1, eL, Fin.cons_zero, le_div_iff₀ (hpos 0)]
          exact hx1.le
        · rw [e1, eL]
          exact (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hp)

namespace Gauge

theorem psi_eq_sum_of_antitone {N : ℕ} (g : Gauge N) {σ : Type*} [Fintype σ] {w : σ → ℝ}
    (hw : ∀ s, 0 ≤ w s) (e : σ ↪ Fin N) (he : ∀ s t, e s < e t → w t ≤ w s)
    (himg : ∀ s, (e s : ℕ) < Fintype.card σ) :
    g.psi w = ∑ s, g.c (e s) * w s := by
  classical
  have hsurj : ∀ j : Fin N, (j : ℕ) < Fintype.card σ → ∃ s, e s = j := by
    have himage : Finset.univ.image (fun s => (e s : ℕ)) = Finset.range (Fintype.card σ) := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hx
        exact Finset.mem_range.2 (himg s)
      · rw [Finset.card_range, Finset.card_image_of_injective _
          (fun a b hab => e.injective (Fin.ext hab)), Finset.card_univ]
    intro j hj
    have : (j : ℕ) ∈ Finset.univ.image (fun s => (e s : ℕ)) := himage ▸ Finset.mem_range.2 hj
    obtain ⟨s, -, hs⟩ := Finset.mem_image.1 this
    exact ⟨s, Fin.ext hs⟩
  let W : Fin N → ℝ := fun j => ∑ s, if e s = j then w s else 0
  have hWe : ∀ s, W (e s) = w s := by
    intro s
    simp only [W, e.injective.eq_iff]
    rw [Finset.sum_ite_eq']
    simp
  have hW0 : ∀ j, 0 ≤ W j := fun j =>
    Finset.sum_nonneg fun s _ => by split_ifs; exacts [hw s, le_rfl]
  have hWout : ∀ j, (∀ s, e s ≠ j) → W j = 0 := fun j hj =>
    Finset.sum_eq_zero fun s _ => by simp [hj s]
  have hWanti : Antitone W := by
    intro i j hij
    by_cases hj : ∃ t, e t = j
    · obtain ⟨t, rfl⟩ := hj
      obtain ⟨s, rfl⟩ := hsurj i (lt_of_le_of_lt hij (himg t))
      rw [hWe, hWe]
      rcases hij.lt_or_eq with hlt | heq
      · exact he s t hlt
      · rw [e.injective heq]
    · push Not at hj
      rw [hWout j hj]
      exact hW0 i
  have hmono : Monovary g.c W := by
    intro i j hij
    have hji : j < i := by
      by_contra hji
      push Not at hji
      exact absurd (hWanti hji) (not_le.2 hij)
    exact g.strictAnti.antitone hji.le
  have hle : ∀ ι : σ ↪ Fin N, ∑ s, g.c (ι s) * w s ≤ ∑ s, g.c (e s) * w s := by
    intro ι
    let f : Set.range ι ≃ Set.range e :=
      (Equiv.ofInjective ι ι.injective).symm.trans (Equiv.ofInjective e e.injective)
    let π : Equiv.Perm (Fin N) := f.extendSubtype
    have hπ : ∀ s, π (ι s) = e s := by
      intro s
      simp only [π]
      rw [Equiv.extendSubtype_apply_of_mem f (ι s) ⟨s, rfl⟩]
      simp [f]
    have hWπ : ∀ j, W (π j) = ∑ s, if ι s = j then w s else 0 := by
      intro j
      simp only [W]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [← hπ s, Equiv.apply_eq_iff_eq]
    have key := hmono.sum_smul_comp_perm_le_sum_smul (σ := π)
    simp only [smul_eq_mul, hWπ] at key
    simp only [W] at key
    rwa [gaugeFacts_sum_indicator g.c w ι, gaugeFacts_sum_indicator g.c w e] at key
  apply le_antisymm
  · have : Nonempty (σ ↪ Fin N) := ⟨e⟩
    exact ciSup_le hle
  · exact g.sum_le_psi w e

theorem conditionG_castLE {N n : ℕ} (g : Gauge N) (h : n ≤ N) (p : ℕ)
    (hG : ConditionG N g.c p) : ConditionG n (fun j => g.c (Fin.castLE h j)) p :=
  gaugeFacts_castLE n N g.c h p g.pos g.strictAnti.antitone hG

theorem sum_lt_of_conditionG {N : ℕ} (g : Gauge N) (p : ℕ) (hG : ConditionG N g.c p)
    (t : Fin N) : ∑ j ∈ Finset.univ.filter (fun j => t < j), g.c j < g.c t := by
  rw [Finset.sum_filter]
  exact gaugeFacts_sum_lt N g.c p g.pos g.strictAnti.antitone hG t

theorem exists_good (N : ℕ) [NeZero N] : ∃ (g : Gauge N) (p₀ : ℕ), ∀ p, p₀ ≤ p → g.Good p := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := NeZero.pos N; omega⟩
  obtain ⟨c, hanti, hpos, hli, p₀, hp₀⟩ := gaugeFacts_exists n
  let g : Gauge (n + 1) := ⟨c, hanti, hpos, hli⟩
  refine ⟨g, max p₀ ⌈20 * g.first / (gaugeKappa (n + 1) * g.last)⌉₊, fun p hp => ⟨?_, ?_⟩⟩
  · exact hp₀ p (le_of_max_le_left hp)
  · exact (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hp)

end Gauge

end LargeCharacteristic

end
