import LargeCharacteristic.LimitLemma.Projection

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

universe u

namespace ProjectedData

variable {p n : ℕ} {g : Gauge (n + 2)} {S : Setting.{u} p (n + 2)} (P : ProjectedData g S)

theorem scale_w_le (i : Fin (n + 2)) : S.centre.w i ≤ S.maxWeight :=
  le_ciSup (f := fun j => S.centre.w j) (Set.finite_range _).bddAbove i

theorem scale_bExt_zero : P.bExt 0 = S.maxWeight := by
  simp [bExt]

theorem scale_bExt_succ (i : Fin (n + 1)) : P.bExt i.succ = P.b i := by
  simp [bExt]

theorem scale_bExt_le (i : Fin (n + 2)) : P.bExt i ≤ S.maxWeight := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [scale_bExt_zero]
  · rw [scale_bExt_succ]
    exact P.b_le j

theorem scale_bExt_nonneg (i : Fin (n + 2)) : 0 ≤ P.bExt i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [scale_bExt_zero]
    exact P.maxWeight_nonneg
  · rw [scale_bExt_succ]
    exact (P.b_pos j).le

theorem scale_eta_le : P.eta ≤ S.maxWeight := by
  unfold eta
  linarith [P.be1_nonneg]

theorem scale_deltaLow_le : P.deltaLow ≤ ((n : ℝ) + 1) * S.maxWeight := by
  unfold deltaLow Setting.defect
  have h1 : ∑ i : Fin (n + 1), P.tail.centre.w i ≤ ∑ _i : Fin (n + 1), S.maxWeight :=
    Finset.sum_le_sum fun i _ => scale_w_le (S := S) i.succ
  have h2 : 0 ≤ ∑ i : Fin (n + 1), (P.tail.ubar (P.Xp i)).toReal :=
    Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  push_cast at h1
  linarith

theorem scale_kappa_le (m : ℕ) : gaugeKappa m ≤ 1 := by
  unfold gaugeKappa
  have : (1 / 6 : ℝ) ^ (m - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

theorem scale_Ln_one_le (m : ℕ) : 1 ≤ gaugeLn m := by
  unfold gaugeLn gaugeL
  have : (1 : ℝ) ≤ (2 * 100) ^ (m ^ 2) := one_le_pow₀ (by norm_num)
  nlinarith

theorem scale_rho_one_le : 1 ≤ g.c 1 / g.c (Fin.last (n + 1)) := by
  rw [le_div_iff₀ (g.pos _), one_mul]
  exact g.strictAnti.antitone (Fin.le_last _)

theorem scale_one_le_Bstar : 1 ≤ gaugeBstar (n + 2) (g.c 1 / g.c (Fin.last (n + 1))) := by
  have hk := gaugeKappa_pos (n + 2 - 1)
  have hk1 := scale_kappa_le (n + 2 - 1)
  have hρ := scale_rho_one_le (g := g)
  have hn : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by norm_cast; omega
  have hnρ : (1 : ℝ) * 1 ≤ ((n + 2 : ℕ) : ℝ) * (g.c 1 / g.c (Fin.last (n + 1))) :=
    mul_le_mul hn hρ zero_le_one (by linarith)
  unfold gaugeBstar gaugeC0
  rw [le_div_iff₀ hk]
  nlinarith

theorem scale_constM_ge : 10 ^ 5 * ((n : ℝ) + 2) * gaugeLn (n + 2) ≤ P.constM := by
  unfold constM gaugeM
  have hB := scale_one_le_Bstar (g := g)
  have hL := scale_Ln_one_le (n + 2)
  have h0 : 0 ≤ 10 ^ 5 * ((n : ℝ) + 2) * gaugeLn (n + 2) := by positivity
  push_cast
  exact le_mul_of_one_le_right h0 hB

theorem scale_one_le_constM : 1 ≤ P.constM := by
  have h := P.scale_constM_ge
  have hL := scale_Ln_one_le (n + 2)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem scale_exists_gap {m : ℕ} (d : Fin m → Fin m → ℝ) {A q : ℝ} (hA : 0 < A)
    (hq : 1 ≤ q) :
    ∃ s ≤ m ^ 2, ∀ i l, ¬ (q ^ s * A < d i l ∧ d i l ≤ q ^ (s + 1) * A) := by
  classical
  let bad : Finset ℕ := (Finset.univ : Finset (Fin m × Fin m)).biUnion fun pr =>
    (Finset.range (m ^ 2 + 1)).filter fun s =>
      q ^ s * A < d pr.1 pr.2 ∧ d pr.1 pr.2 ≤ q ^ (s + 1) * A
  have hone : ∀ pr : Fin m × Fin m, ((Finset.range (m ^ 2 + 1)).filter fun s =>
      q ^ s * A < d pr.1 pr.2 ∧ d pr.1 pr.2 ≤ q ^ (s + 1) * A).card ≤ 1 := by
    intro pr
    rw [Finset.card_le_one]
    intro s hs s' hs'
    simp only [Finset.mem_filter] at hs hs'
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq (show _ + 1 ≤ _ from h)) hA.le
      linarith [hs.2.2, hs'.2.1]
    · have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq (show _ + 1 ≤ _ from h)) hA.le
      linarith [hs.2.1, hs'.2.2]
  have hcard : bad.card < (Finset.range (m ^ 2 + 1)).card := by
    refine lt_of_le_of_lt Finset.card_biUnion_le ?_
    calc ∑ pr ∈ (Finset.univ : Finset (Fin m × Fin m)), ((Finset.range (m ^ 2 + 1)).filter
          fun s => q ^ s * A < d pr.1 pr.2 ∧ d pr.1 pr.2 ≤ q ^ (s + 1) * A).card
        ≤ ∑ _pr ∈ (Finset.univ : Finset (Fin m × Fin m)), 1 := Finset.sum_le_sum fun pr _ => hone pr
      _ = m ^ 2 := by simp [sq]
      _ < (Finset.range (m ^ 2 + 1)).card := by simp
  obtain ⟨s, hs, hsb⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨s, Nat.lt_succ_iff.1 (Finset.mem_range.1 hs), fun i l h => hsb ?_⟩
  exact Finset.mem_biUnion.2 ⟨(i, l), Finset.mem_univ _, Finset.mem_filter.2 ⟨hs, h⟩⟩

theorem scale_exists_notMem_span {ι : Type*} [Finite ι] (v : ι → ℝ) {a b : ℝ}
    (hab : a < b) (R : ℝ) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ R - x ∉ Submodule.span ℚ (Set.range v) := by
  by_contra hcon
  push Not at hcon
  have hc : ((Submodule.span ℚ (Set.range v) : Submodule ℚ ℝ) : Set ℝ).Countable := by
    have : Countable (Submodule.span ℚ (Set.range v)) := inferInstance
    exact Set.countable_coe_iff.mp this
  have hT : (Set.Icc a b).Countable := by
    have hsub : Set.Icc a b ⊆ (fun y => R - y) '' (Submodule.span ℚ (Set.range v) : Set ℝ) :=
      fun x hx => ⟨R - x, hcon x hx.1 hx.2, by ring⟩
    exact (hc.image _).mono hsub
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Icc_real hab] at hT
  exact absurd hT (not_le.2 Cardinal.aleph0_lt_continuum)

theorem scale_class_bddAbove (Z1 : ℝ) (l : Fin (n + 2)) :
    BddAbove {t | ∃ i, |P.bExt i - P.bExt l| ≤ Z1 / gaugeL ∧ P.bExt i = t} :=
  by
  refine Set.Finite.bddAbove ((Set.finite_range P.bExt).subset ?_)
  rintro _ ⟨i, _, hi⟩
  exact ⟨i, hi⟩

theorem scale_class_nonempty {Z1 : ℝ} (hZ : 0 ≤ Z1) (l : Fin (n + 2)) :
    {t | ∃ i, |P.bExt i - P.bExt l| ≤ Z1 / gaugeL ∧ P.bExt i = t}.Nonempty :=
  ⟨P.bExt l, show ∃ i, _ from ⟨l, by rw [sub_self, abs_zero]; unfold gaugeL; positivity, rfl⟩⟩

theorem scale_le_class {Z1 : ℝ} (hZ : 0 ≤ Z1) (l : Fin (n + 2)) :
    P.bExt l ≤ sSup {t | ∃ i, |P.bExt i - P.bExt l| ≤ Z1 / gaugeL ∧ P.bExt i = t} :=
  le_csSup (P.scale_class_bddAbove Z1 l)
    ⟨l, by rw [sub_self, abs_zero]; unfold gaugeL; positivity, rfl⟩

theorem scale_class_le {Z1 : ℝ} (hZ : 0 ≤ Z1) (l : Fin (n + 2)) :
    sSup {t | ∃ i, |P.bExt i - P.bExt l| ≤ Z1 / gaugeL ∧ P.bExt i = t} ≤
      P.bExt l + Z1 / gaugeL := by
  refine csSup_le (P.scale_class_nonempty hZ l) ?_
  rintro t ⟨i, hi, rfl⟩
  linarith [le_abs_self (P.bExt i - P.bExt l)]

theorem scale_class_lt {Z1 : ℝ} (hZ : 0 ≤ Z1)
    (hgap : ∀ i l, |P.bExt i - P.bExt l| ≤ Z1 / gaugeL ∨ 2 * Z1 < |P.bExt i - P.bExt l|)
    {l : Fin (n + 2)} (hl : P.IsLow Z1 l) :
    sSup {t | ∃ i, |P.bExt i - P.bExt l| ≤ Z1 / gaugeL ∧ P.bExt i = t} <
      S.maxWeight - 2 * Z1 := by
  have hfin : {t | ∃ i, |P.bExt i - P.bExt l| ≤ Z1 / gaugeL ∧ P.bExt i = t}.Finite :=
    (Set.finite_range P.bExt).subset (by rintro _ ⟨i, _, hi⟩; exact ⟨i, hi⟩)
  obtain ⟨i, hi, heq⟩ := (P.scale_class_nonempty hZ l).csSup_mem hfin
  rw [← heq]
  have hLZ : Z1 / gaugeL ≤ Z1 := div_le_self hZ (by norm_num [gaugeL])
  have hLZ0 : 0 ≤ Z1 / gaugeL := by unfold gaugeL; positivity
  unfold IsLow at hl
  have hiR := P.scale_bExt_le i
  rcases hgap i 0 with h | h
  · rw [scale_bExt_zero] at h
    exfalso
    rcases hgap l 0 with h' | h'
    · rw [scale_bExt_zero] at h'
      linarith
    · rw [scale_bExt_zero] at h'
      rw [abs_le] at h hi
      rw [lt_abs] at h'
      rcases h' with h' | h' <;> linarith
  · rw [scale_bExt_zero, lt_abs] at h
    rcases h with h | h <;> linarith

theorem scale_om1_low {Z1 Xs : ℝ} {l : Fin (n + 2)} (hl : P.IsLow Z1 l) :
    P.om1 Z1 Xs l = Z1 + sSup {t | ∃ i, |P.bExt i - P.bExt l| ≤ Z1 / gaugeL ∧ P.bExt i = t} := by
  classical
  simp only [om1, if_pos hl]

theorem scale_om1_not_low {Z1 Xs : ℝ} {l : Fin (n + 2)} (hl : ¬ P.IsLow Z1 l) :
    P.om1 Z1 Xs l = S.maxWeight - Xs := by
  classical
  simp only [om1, if_neg hl]

theorem scale_not_isLow_zero {Z1 : ℝ} (hZ : 0 ≤ Z1) : ¬ P.IsLow Z1 0 := by
  unfold IsLow
  rw [scale_bExt_zero, sub_self, abs_zero, not_lt]
  unfold gaugeL
  positivity

theorem exists_scaleData (heta : 0 < P.eta) : Nonempty P.ScaleData := by
  classical
  set R := S.maxWeight with hR
  set Sv := max P.eta P.deltaLow with hSvdef
  have hSv : 0 < Sv := lt_max_of_lt_left heta
  have hR0 : 0 ≤ R := P.maxWeight_nonneg
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hSvR : Sv ≤ ((n : ℝ) + 2) * R := by
    refine max_le ?_ ?_
    · nlinarith [P.scale_eta_le]
    · nlinarith [P.scale_deltaLow_le]
  have hL0 : (0 : ℝ) < gaugeL := by norm_num [gaugeL]
  obtain ⟨s, hs, hgap0⟩ := scale_exists_gap (fun i l => |P.bExt i - P.bExt l|) hSv
    (q := 2 * gaugeL) (by norm_num [gaugeL])
  set Z1 := gaugeL * (2 * gaugeL) ^ s * Sv with hZ1
  have hZL : Z1 / gaugeL = (2 * gaugeL) ^ s * Sv := by
    rw [hZ1]
    field_simp
  have h2Z : 2 * Z1 = (2 * gaugeL) ^ (s + 1) * Sv := by
    rw [hZ1, pow_succ]
    ring
  have hgap : ∀ i l, |P.bExt i - P.bExt l| ≤ Z1 / gaugeL ∨ 2 * Z1 < |P.bExt i - P.bExt l| := by
    intro i l
    by_contra h
    push Not at h
    rw [hZL, h2Z] at h
    exact hgap0 i l ⟨h.1, h.2⟩
  have hpow1 : (1 : ℝ) ≤ (2 * gaugeL) ^ s := one_le_pow₀ (by norm_num [gaugeL])
  have hZ1ge : gaugeL * Sv ≤ Z1 := by
    rw [hZ1]
    have := mul_le_mul_of_nonneg_left hpow1 hL0.le
    nlinarith
  have hZ1pos : 0 < Z1 := lt_of_lt_of_le (mul_pos hL0 hSv) hZ1ge
  have hZ1le : Z1 ≤ gaugeLn (n + 2) * Sv := by
    rw [hZ1, gaugeLn]
    have hp := pow_le_pow_right₀ (by norm_num [gaugeL] : (1 : ℝ) ≤ 2 * gaugeL) hs
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hL0.le) hSv.le
  have hM := P.scale_constM_ge
  have hM1 := P.scale_one_le_constM
  have hMpos : 0 < P.constM := lt_of_lt_of_le one_pos hM1
  have hLn := scale_Ln_one_le (n + 2)
  have hab : Z1 / (2 * P.constM) < Z1 / P.constM :=
    div_lt_div_of_pos_left hZ1pos hMpos (by linarith)
  let U : {l // P.IsLow Z1 l} → ℝ := fun l => P.om1 Z1 0 l
  obtain ⟨Xs, hXs1, hXs2, hspan⟩ := scale_exists_notMem_span U hab R
  have himg : (fun l => P.om1 Z1 Xs l) '' {l | P.IsLow Z1 l} = Set.range U := by
    ext t
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact ⟨⟨l, hl⟩, (P.scale_om1_low (Xs := 0) hl).trans (P.scale_om1_low (Xs := Xs) hl).symm⟩
    · rintro ⟨⟨l, hl⟩, rfl⟩
      exact ⟨l, hl, (P.scale_om1_low (Xs := Xs) hl).trans (P.scale_om1_low (Xs := 0) hl).symm⟩
  have hX0 : 0 ≤ Xs := le_trans (by positivity) hXs1
  have hXZ : Xs ≤ Z1 := hXs2.trans (div_le_self hZ1pos.le hM1)
  have hXM : Xs * P.constM ≤ Z1 := (le_div_iff₀ hMpos).1 hXs2
  have hXdel : Xs ≤ gaugeDelta * R := by
    have hNL : 0 < ((n : ℝ) + 2) * gaugeLn (n + 2) := by positivity
    have key : Xs * 10 ^ 5 * (((n : ℝ) + 2) * gaugeLn (n + 2)) ≤ R * (((n : ℝ) + 2) * gaugeLn (n + 2)) := by
      calc Xs * 10 ^ 5 * (((n : ℝ) + 2) * gaugeLn (n + 2))
          = Xs * (10 ^ 5 * ((n : ℝ) + 2) * gaugeLn (n + 2)) := by ring
        _ ≤ Xs * P.constM := mul_le_mul_of_nonneg_left hM hX0
        _ ≤ Z1 := hXM
        _ ≤ gaugeLn (n + 2) * Sv := hZ1le
        _ ≤ gaugeLn (n + 2) * (((n : ℝ) + 2) * R) := mul_le_mul_of_nonneg_left hSvR (by linarith)
        _ = R * (((n : ℝ) + 2) * gaugeLn (n + 2)) := by ring
    have h5 := le_of_mul_le_mul_right key hNL
    unfold gaugeDelta
    linarith
  have hXR : Xs ≤ R := by
    have : gaugeDelta * R ≤ R := by unfold gaugeDelta; nlinarith
    linarith
  have hLZ : Z1 / gaugeL ≤ Z1 := div_le_self hZ1pos.le (by norm_num [gaugeL])
  refine ⟨⟨Z1, Xs, hZ1ge, hZ1le, hXs1, hXs2, hgap, ?_, hXdel, ?_, ?_, ?_⟩⟩
  · rw [himg]
    exact hspan
  · intro l hl
    rw [P.scale_om1_low hl]
    have := P.scale_class_lt hZ1pos.le hgap hl
    linarith
  · intro i
    by_cases hl : P.IsLow Z1 i.succ
    · rw [P.scale_om1_low hl]
      have := P.scale_class_le hZ1pos.le i.succ
      have h2 := P.scale_bExt_succ i
      linarith
    · rw [P.scale_om1_not_low hl]
      unfold IsLow at hl
      rw [not_lt, scale_bExt_succ, abs_le] at hl
      linarith [hl.1]
  · intro l
    by_cases hl : P.IsLow Z1 l
    · rw [P.scale_om1_low hl]
      have := P.scale_le_class hZ1pos.le l
      linarith [P.scale_bExt_nonneg l]
    · rw [P.scale_om1_not_low hl]
      linarith

theorem scale_psi_tail_le_add (v v' : Fin (n + 1) → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i, v i ≤ v' i + t) :
    (tailGauge g).psi v ≤ (tailGauge g).psi v' + t * ((n : ℝ) + 1) * g.c 1 := by
  have : Nonempty (Fin (n + 1) ↪ Fin (n + 1)) := ⟨Function.Embedding.refl _⟩
  rw [Gauge.psi]
  refine ciSup_le fun ι => ?_
  have h1 : ∑ s, (tailGauge g).c (ι s) * v s ≤
      ∑ s, ((tailGauge g).c (ι s) * v' s + t * g.c 1) := by
    refine Finset.sum_le_sum fun s _ => ?_
    have hc : 0 < (tailGauge g).c (ι s) := (tailGauge g).pos _
    have hc1 : (tailGauge g).c (ι s) ≤ g.c 1 := by
      show g.c (ι s).succ ≤ g.c 1
      refine g.strictAnti.antitone ?_
      rw [← Fin.succ_zero_eq_one]
      exact Fin.succ_le_succ_iff.2 (Fin.zero_le _)
    have := h s
    nlinarith
  rw [Finset.sum_add_distrib] at h1
  have h2 := (tailGauge g).sum_le_psi v' ι
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  push_cast at h1
  nlinarith

theorem scale_Z1_pos (heta : 0 < P.eta) (sc : P.ScaleData) : 0 < sc.Z1 := by
  have h1 := sc.Z1_ge
  have h2 : 0 < gaugeL * max P.eta P.deltaLow :=
    mul_pos (by norm_num [gaugeL]) (lt_max_of_lt_left heta)
  linarith

theorem scale_Xs_nonneg (heta : 0 < P.eta) (sc : P.ScaleData) : 0 ≤ sc.Xs := by
  have h1 := sc.Xs_ge
  have hM := P.scale_one_le_constM
  have : 0 ≤ sc.Z1 / (2 * P.constM) := div_nonneg (P.scale_Z1_pos heta sc).le (by linarith)
  linarith

theorem scale_om1_zero (heta : 0 < P.eta) (sc : P.ScaleData) :
    P.om1 sc.Z1 sc.Xs 0 = S.maxWeight - sc.Xs :=
  P.scale_om1_not_low (P.scale_not_isLow_zero (P.scale_Z1_pos heta sc).le)

theorem scale_om1_le_zero (sc : P.ScaleData) (i : Fin (n + 2)) :
    P.om1 sc.Z1 sc.Xs i ≤ S.maxWeight - sc.Xs := by
  by_cases hl : P.IsLow sc.Z1 i
  · exact (sc.om1_low_lt i hl).le
  · rw [P.scale_om1_not_low hl]

theorem outputBound_om1 (hG : ConditionG (n + 2) g.c p) (heta : 0 < P.eta) (sc : P.ScaleData) :
    OutputBound g S.centre.w
      (P.splitCentre P.cu P.constantCoeff_cu (P.om1 sc.Z1 sc.Xs) sc.om1_nonneg)
      (Fin.cons P.be1 P.be) := by
  have hZ1pos := P.scale_Z1_pos heta sc
  have hX0 := P.scale_Xs_nonneg heta sc
  have h0 := P.scale_om1_zero heta sc
  have hle0 := P.scale_om1_le_zero sc
  refine ⟨fun i => ?_, ?_⟩
  · show P.om1 sc.Z1 sc.Xs i ≤ S.maxWeight
    linarith [hle0 i]
  show g.psi (P.om1 sc.Z1 sc.Xs) ≤ g.psi S.centre.w - gaugeKappa (n + 1 + 1) *
    g.c (Fin.last (n + 1)) * (∑ i, S.centre.w i - ∑ i, (Fin.cons P.be1 P.be : Fin (n + 2) → ℝ) i)
  rw [psi_eq_of_forall_le_zero g sc.om1_nonneg (fun i => by rw [h0]; exact hle0 i),
    psi_eq_of_forall_le_zero g S.centre.nonneg (fun i => by rw [P.w_zero]; exact scale_w_le i),
    Fin.sum_univ_succ, Fin.sum_univ_succ (f := (Fin.cons P.be1 P.be : Fin (n + 2) → ℝ)),
    Fin.cons_zero, h0, P.w_zero]
  simp only [Fin.cons_succ]
  have hDe : P.deltaLow = ∑ i : Fin (n + 1), S.centre.w i.succ - ∑ i, P.be i := rfl
  have hpsiw : (tailGauge g).psi (Fin.tail S.centre.w) =
      (tailGauge g).psi (fun i : Fin (n + 1) => S.centre.w i.succ) := rfl
  have hpsib := P.psi_le
  have htail := scale_psi_tail_le_add (g := g) (Fin.tail (P.om1 sc.Z1 sc.Xs)) P.b
    (by linarith : (0 : ℝ) ≤ 2 * sc.Z1) (fun i => sc.om1_le i)
  have hG' := ((conditionG_add_two n g.c p).1 hG).2.1
  have hc0 := g.pos 0
  have hc1 := g.pos 1
  have hcl := g.pos (Fin.last (n + 1))
  have hcl1 : g.c (Fin.last (n + 1)) ≤ g.c 1 := g.strictAnti.antitone (Fin.le_last _)
  have hM1 := P.scale_one_le_constM
  have hc0M : 8 * ((n : ℝ) + 2) * P.constM * g.c 1 ≤ g.c 0 := by
    have := (le_div_iff₀ hc1).1 hG'
    unfold constM
    push_cast at this
    linarith
  have hXM : sc.Z1 ≤ sc.Xs * (2 * P.constM) := (div_le_iff₀ (by linarith)).1 sc.Xs_ge
  have hA : 4 * ((n : ℝ) + 2) * g.c 1 * sc.Z1 ≤ g.c 0 * sc.Xs := by
    have e1 : 4 * ((n : ℝ) + 2) * g.c 1 * sc.Z1 ≤ 4 * ((n : ℝ) + 2) * g.c 1 * (sc.Xs * (2 * P.constM)) :=
      mul_le_mul_of_nonneg_left hXM (by positivity)
    have e2 : (8 * ((n : ℝ) + 2) * P.constM * g.c 1) * sc.Xs ≤ g.c 0 * sc.Xs :=
      mul_le_mul_of_nonneg_right hc0M hX0
    nlinarith
  have hk := gaugeKappa_succ (n := n + 1) (by omega)
  have hkpos := gaugeKappa_pos (n + 1)
  have hk1 : gaugeKappa (n + 1) ≤ 1 := scale_kappa_le _
  have heZ : P.eta ≤ sc.Z1 := by
    have := sc.Z1_ge
    have : P.eta ≤ max P.eta P.deltaLow := le_max_left _ _
    have : max P.eta P.deltaLow ≤ gaugeL * max P.eta P.deltaLow := by
      have : 0 ≤ max P.eta P.deltaLow := le_trans heta.le (le_max_left _ _)
      unfold gaugeL; nlinarith
    linarith
  have hB : gaugeKappa (n + 1 + 1) * g.c (Fin.last (n + 1)) * P.eta ≤ g.c 1 * sc.Z1 := by
    rw [hk]
    have e1 : gaugeKappa (n + 1) / 6 * g.c (Fin.last (n + 1)) ≤ g.c 1 := by
      have : gaugeKappa (n + 1) / 6 ≤ 1 := by linarith
      calc gaugeKappa (n + 1) / 6 * g.c (Fin.last (n + 1)) ≤ 1 * g.c 1 :=
            mul_le_mul this hcl1 hcl.le zero_le_one
        _ = g.c 1 := one_mul _
    exact mul_le_mul e1 heZ heta.le hc1.le
  have hDe0 : 0 ≤ P.deltaLow := P.defect_nonneg
  have hC : gaugeKappa (n + 1 + 1) * g.c (Fin.last (n + 1)) * P.deltaLow ≤
      gaugeKappa (n + 1) * g.c (Fin.last (n + 1)) * P.deltaLow := by
    rw [hk]
    have : gaugeKappa (n + 1) / 6 ≤ gaugeKappa (n + 1) := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hcl.le) hDe0
  have hbe1 : P.eta = S.maxWeight - P.be1 := rfl
  have hdl : P.tail.defect P.Xp = P.deltaLow := rfl
  rw [hdl] at hpsib
  rw [hpsiw]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hZc : 0 ≤ g.c 1 * sc.Z1 := mul_nonneg hc1.le hZ1pos.le
  have hexp : gaugeKappa (n + 1 + 1) * g.c (Fin.last (n + 1)) *
      (S.maxWeight + ∑ i : Fin (n + 1), S.centre.w i.succ - (P.be1 + ∑ i, P.be i)) =
      gaugeKappa (n + 1 + 1) * g.c (Fin.last (n + 1)) * P.eta +
        gaugeKappa (n + 1 + 1) * g.c (Fin.last (n + 1)) * P.deltaLow := by
    rw [hDe, hbe1]; ring
  rw [hexp]
  have e3 : 2 * sc.Z1 * ((n : ℝ) + 1) * g.c 1 = 2 * ((n : ℝ) + 1) * (g.c 1 * sc.Z1) := by ring
  have e4 : 4 * ((n : ℝ) + 2) * g.c 1 * sc.Z1 = 4 * ((n : ℝ) + 2) * (g.c 1 * sc.Z1) := by ring
  nlinarith

theorem scale_pow_mem {σ k : Type*} [Fintype σ] [Field k] (C : Centre σ k)
    {y : MvPowerSeries σ k} {w : ℝ} (hy : y ∈ C.ideal w) : ∀ m : ℕ, y ^ m ∈ C.ideal (m * w)
  | 0 => by
      rw [pow_zero, Nat.cast_zero, zero_mul, C.ideal_of_nonpos le_rfl]
      exact Submodule.mem_top
  | m + 1 => by
      have h := C.ideal_mul_le _ _ (Ideal.mul_mem_mul (scale_pow_mem C hy m) hy)
      rw [pow_succ]
      have e : ((m + 1 : ℕ) : ℝ) * w = m * w + w := by push_cast; ring
      rw [e]
      exact h

theorem scale_prod_mem {σ k : Type*} [Fintype σ] [Field k] [DecidableEq σ]
    (C : Centre σ k) (Y : σ → MvPowerSeries σ k) (w : σ → ℝ) (hY : ∀ s, Y s ∈ C.ideal (w s))
    (b : σ →₀ ℕ) (t : Finset σ) : ∏ s ∈ t, Y s ^ b s ∈ C.ideal (∑ s ∈ t, (b s : ℝ) * w s) := by
  induction t using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, C.ideal_of_nonpos le_rfl]
      exact Submodule.mem_top
  | insert s t hs ih =>
      rw [Finset.prod_insert hs, Finset.sum_insert hs]
      exact C.ideal_mul_le _ _ (Ideal.mul_mem_mul (scale_pow_mem C (hY s) (b s)) ih)

theorem scale_ideal_le_of_mem {σ k : Type*} [Fintype σ] [Field k] {C C' : Centre σ k}
    (hw : C'.w = C.w) (hY : ∀ s, C'.Y s ∈ C.ideal (C.w s)) (a : ℝ) :
    C'.ideal a ≤ C.ideal a := by
  classical
  refine Ideal.span_le.2 ?_
  rintro _ ⟨b, hb, rfl⟩
  have h := scale_prod_mem C C'.Y C.w hY b Finset.univ
  rw [hw] at hb
  exact C.ideal_antitone hb h

def scale_tailCentre (ω : Fin (n + 2) → ℝ) (hω : ∀ i, 0 ≤ ω i) :
    Centre (Fin (n + 1)) S.k :=
  ⟨P.Xp, fun i => ω i.succ, P.Xp_isParameters, fun i => hω i.succ⟩

theorem scale_embA_mem (c : MvPowerSeries (Fin (n + 1)) S.k) (hc : constantCoeff c = 0)
    (ω : Fin (n + 2) → ℝ) (hω : ∀ i, 0 ≤ ω i) {a : ℝ} {h : MvPowerSeries (Fin (n + 1)) S.k}
    (hh : h ∈ (P.scale_tailCentre ω hω).ideal a) :
    S.embA h ∈ (P.splitCentre c hc ω hω).ideal a := by
  have hle : Ideal.map S.embA ((P.scale_tailCentre ω hω).ideal a) ≤
      (P.splitCentre c hc ω hω).ideal a := by
    rw [Centre.ideal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨ν, hν, rfl⟩, rfl⟩
    have heq : S.embA (familyMonomial (P.scale_tailCentre ω hω).Y ν) =
        familyMonomial (P.splitCentre c hc ω hω).Y (Finsupp.cons 0 ν) := by
      rw [familyMonomial, familyMonomial, map_prod, Fin.prod_univ_succ (n := n + 1)]
      simp only [map_pow, Finsupp.cons_zero, pow_zero, one_mul, Finsupp.cons_succ, splitCentre,
        scale_tailCentre, Fin.cons_succ]
    rw [heq]
    refine Centre.familyMonomial_mem_ideal _ ?_
    have e : exponentWeight (P.splitCentre c hc ω hω).w (Finsupp.cons 0 ν) =
        exponentWeight (P.scale_tailCentre ω hω).w ν := by
      simp only [exponentWeight, Fin.sum_univ_succ, Finsupp.cons_zero, Finsupp.cons_succ,
        splitCentre, scale_tailCentre, Nat.cast_zero, zero_mul, zero_add]
    rw [e]
    exact hν
  exact hle (Ideal.mem_map_of_mem _ hh)

theorem scale_hasSubst (c : MvPowerSeries (Fin (n + 1)) S.k) (hc : constantCoeff c = 0) :
    MvPowerSeries.HasSubst (Fin.cons c X : Fin (n + 2) → MvPowerSeries (Fin (n + 1)) S.k) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun s => by
    refine Fin.cases ?_ (fun i => ?_) s
    · simpa using hc
    · simp

def scale_retract (c : MvPowerSeries (Fin (n + 1)) S.k) (hc : constantCoeff c = 0) :
    S.Ser →ₐ[S.k] MvPowerSeries (Fin (n + 1)) S.k :=
  MvPowerSeries.substAlgHom (scale_hasSubst c hc)

theorem scale_retract_X_zero (c : MvPowerSeries (Fin (n + 1)) S.k)
    (hc : constantCoeff c = 0) : scale_retract c hc (X 0) = c := by
  simp [scale_retract, MvPowerSeries.subst_X (scale_hasSubst c hc)]

theorem scale_retract_embA (c : MvPowerSeries (Fin (n + 1)) S.k)
    (hc : constantCoeff c = 0) (h : MvPowerSeries (Fin (n + 1)) S.k) :
    scale_retract c hc (S.embA h) = h := by
  simp only [scale_retract, MvPowerSeries.substAlgHom_apply, Setting.embA, tailEmb,
    MvPowerSeries.rename_eq_subst]
  rw [MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.HasSubst.X_comp _)
    (scale_hasSubst c hc)]
  have e : (fun s => MvPowerSeries.subst (Fin.cons c X : Fin (n + 2) → MvPowerSeries (Fin (n + 1)) S.k)
      ((X ∘ Fin.succ : Fin (n + 1) → S.Ser) s)) = (X : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) S.k) := by
    funext s
    simp [MvPowerSeries.subst_X (scale_hasSubst c hc)]
  rw [e, MvPowerSeries.subst_self]
  rfl

theorem scale_retract_mem (c : MvPowerSeries (Fin (n + 1)) S.k) (hc : constantCoeff c = 0)
    (ω : Fin (n + 2) → ℝ) (hω : ∀ i, 0 ≤ ω i) {a : ℝ} {h : S.Ser}
    (hh : h ∈ (P.splitCentre c hc ω hω).ideal a) :
    scale_retract c hc h ∈ (P.scale_tailCentre ω hω).ideal a := by
  have hle : Ideal.map (scale_retract c hc) ((P.splitCentre c hc ω hω).ideal a) ≤
      (P.scale_tailCentre ω hω).ideal a := by
    rw [Centre.ideal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    have hY0 : scale_retract c hc ((P.splitCentre c hc ω hω).Y 0) = 0 := by
      simp [splitCentre, scale_retract_X_zero, scale_retract_embA]
    have hYs : ∀ i, scale_retract c hc ((P.splitCentre c hc ω hω).Y i.succ) = P.Xp i := by
      intro i
      simp [splitCentre, scale_retract_embA]
    rw [familyMonomial, map_prod, Fin.prod_univ_succ (n := n + 1), map_pow, hY0]
    simp only [map_pow, hYs]
    rcases Nat.eq_zero_or_pos (b 0) with h0 | h0
    · rw [h0, pow_zero, one_mul]
      have hw : a ≤ exponentWeight (P.scale_tailCentre ω hω).w (Finsupp.tail b) := by
        rw [exponentWeight, Fin.sum_univ_succ (n := n + 1), h0] at hb
        simpa [exponentWeight, Finsupp.tail_apply, scale_tailCentre, splitCentre] using hb
      have := (P.scale_tailCentre ω hω).familyMonomial_mem_ideal hw
      simpa [familyMonomial, Finsupp.tail_apply, scale_tailCentre] using this
    · rw [zero_pow h0.ne', zero_mul]
      exact Ideal.zero_mem _
  exact hle (Ideal.mem_map_of_mem _ hh)

theorem scale_Fbar_antitone {a a' : ℝ} (h : a ≤ a') : S.Fbar a' ≤ S.Fbar a :=
  Ideal.map_mono (Ideal.comap_mono (S.centre.ideal_antitone h))

theorem scale_mem_Fbar_x {a : ℝ} (ha : 0 ≤ a) (hab : a < P.be1) :
    X 0 - S.embA P.cu ∈ S.Fbar a := by
  have h1 : ENNReal.ofReal a < S.ubar (X 0 - S.embA P.cu) := by
    rw [P.ubar_x_sub_cu]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ha hab)).2 hab
  unfold Setting.ubar at h1
  obtain ⟨a', h2⟩ := lt_iSup_iff.1 h1
  obtain ⟨hmem, h3⟩ := lt_iSup_iff.1 h2
  rw [ENNReal.ofReal, ENNReal.coe_lt_coe, Real.toNNReal_lt_iff_lt_coe ha] at h3
  have h4 : a ≤ (a' : ℝ) := h3.le
  exact scale_Fbar_antitone h4 hmem

theorem scale_le_value_of_dominates {V : Centre (Fin (n + 2)) S.k} (hV : S.Dominates V)
    (h : S.Ser) : S.ubar h ≤ V.value h :=
  iSup₂_le fun a ha => V.le_value (hV a a.2 ha)

theorem scale_constantCoeff_straighten {σ k : Type*} [Fintype σ] [Field k]
    (ψ : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k) {f : MvPowerSeries σ k}
    (hf : constantCoeff f = 0) : constantCoeff (ψ f) = 0 := by
  by_contra h
  have h1 : IsUnit (constantCoeff (ψ f)) := (isUnit_iff_ne_zero (a := constantCoeff (ψ f))).2 h
  have hu : IsUnit (ψ f) := MvPowerSeries.isUnit_iff_constantCoeff.2 h1
  have hu' : IsUnit f := (isUnit_map_iff ψ f).1 hu
  have h2 : IsUnit (constantCoeff f) := MvPowerSeries.isUnit_iff_constantCoeff.1 hu'
  rw [hf] at h2
  exact not_isUnit_zero h2

theorem scale_om1_ge_low (heta : 0 < P.eta) (sc : P.ScaleData) {l : Fin (n + 2)}
    (hl : P.IsLow sc.Z1 l) : sc.Z1 + P.bExt l ≤ P.om1 sc.Z1 sc.Xs l := by
  rw [P.scale_om1_low hl]
  linarith [P.scale_le_class (P.scale_Z1_pos heta sc).le l]

theorem scale_V0_w_zero {sc : P.ScaleData} (pr : P.ScalePair sc) :
    pr.V0.w 0 = S.maxWeight := by
  simp [ScalePair.V0, centreVCap, splitCentre]

theorem scale_V0_w_succ {sc : P.ScaleData} (pr : P.ScalePair sc) (i : Fin (n + 1)) :
    pr.V0.w i.succ = min (P.b i + pr.Za) S.maxWeight := by
  simp [ScalePair.V0, centreVCap, splitCentre]

theorem scale_V0_w_le (sc : P.ScaleData) (pr : P.ScalePair sc) (s : Fin (n + 2)) :
    pr.V0.w s ≤ S.maxWeight ∧ pr.V0.w s ≤ P.bExt s + pr.Za := by
  have hZa : (0 : ℝ) ≤ pr.Za := pr.Za.2
  refine Fin.cases ?_ (fun i => ?_) s
  · rw [scale_V0_w_zero, scale_bExt_zero]
    exact ⟨le_rfl, by linarith⟩
  · rw [scale_V0_w_succ, scale_bExt_succ]
    exact ⟨min_le_right _ _, min_le_left _ _⟩

theorem scale_Za_gap (heta : 0 < P.eta) (sc : P.ScaleData) (pr : P.ScalePair sc) :
    49 / 50 * sc.Z1 ≤ sc.Z1 - pr.Za ∧ P.eta ≤ sc.Z1 - pr.Za := by
  have h1 := pr.Za_le
  have h2 := sc.Z1_ge
  have h3 : P.eta ≤ max P.eta P.deltaLow := le_max_left _ _
  have h4 : gaugeL = 100 := rfl
  rw [h4] at h2
  constructor <;> linarith

theorem scale_key (heta : 0 < P.eta) {sc : P.ScaleData} (pr : P.ScalePair sc) :
    pr.c0 - P.cu ∈ (P.scale_tailCentre (P.om1 sc.Z1 sc.Xs) sc.om1_nonneg).ideal
      (S.maxWeight - sc.Xs) := by
  classical
  obtain ⟨ψ, hψ⟩ := (isParameters_iff_isStraightenable P.Xp).1 P.Xp_isParameters
  have hV0 : S.Dominates pr.V0 := P.dominates_centreVCap pr.c0 pr.constantCoeff_c0 pr.dominates
  have hmem : ∀ a : ℝ, 0 ≤ a → a < P.be1 →
      pr.c0 - P.cu ∈ (P.scale_tailCentre pr.V0.w pr.V0.nonneg).ideal a := by
    intro a ha hab
    have h2 := hV0 a ha (P.scale_mem_Fbar_x ha hab)
    have h3 := P.scale_retract_mem pr.c0 pr.constantCoeff_c0 pr.V0.w pr.V0.nonneg h2
    simpa [map_sub, scale_retract_X_zero, scale_retract_embA] using h3
  have hsupp0 : ∀ ν, coeff ν (ψ (pr.c0 - P.cu)) ≠ 0 →
      P.be1 ≤ exponentWeight (P.scale_tailCentre pr.V0.w pr.V0.nonneg).w ν := by
    intro ν hν
    by_contra hlt
    push Not at hlt
    have hw0 := WeightedInitialForm.exponentWeight_nonneg
      (P.scale_tailCentre pr.V0.w pr.V0.nonneg).nonneg ν
    have h := ((P.scale_tailCentre pr.V0.w pr.V0.nonneg).mem_ideal_iff (φ := ψ) hψ _ _).1
      (hmem ((exponentWeight (P.scale_tailCentre pr.V0.w pr.V0.nonneg).w ν + P.be1) / 2)
        (by linarith) (by linarith)) ν hν
    linarith
  have hcc : constantCoeff (ψ (pr.c0 - P.cu)) = 0 :=
    scale_constantCoeff_straighten ψ (by rw [map_sub, pr.constantCoeff_c0, P.constantCoeff_cu, sub_zero])
  refine ((P.scale_tailCentre (P.om1 sc.Z1 sc.Xs) sc.om1_nonneg).mem_ideal_iff (φ := ψ) hψ _ _).2 ?_
  intro ν hν
  have hν0 : ν ≠ 0 := by
    rintro rfl
    exact hν (by rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hcc)
  have hbe := hsupp0 ν hν
  have hZ1pos := P.scale_Z1_pos heta sc
  have hX0 := P.scale_Xs_nonneg heta sc
  obtain ⟨hgap1, hgap2⟩ := P.scale_Za_gap heta sc pr
  simp only [exponentWeight, scale_tailCentre] at hbe ⊢
  by_cases hB : ∃ i, ν i ≠ 0 ∧ ¬ P.IsLow sc.Z1 i.succ
  · obtain ⟨i, hi, hil⟩ := hB
    have h1 : (1 : ℝ) ≤ ν i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hi
    have h2 : P.om1 sc.Z1 sc.Xs i.succ = S.maxWeight - sc.Xs := P.scale_om1_not_low hil
    have h3 : (ν i : ℝ) * P.om1 sc.Z1 sc.Xs i.succ ≤ ∑ j, (ν j : ℝ) * P.om1 sc.Z1 sc.Xs j.succ :=
      Finset.single_le_sum (f := fun j => (ν j : ℝ) * P.om1 sc.Z1 sc.Xs j.succ)
        (fun j _ => mul_nonneg (Nat.cast_nonneg _) (sc.om1_nonneg _)) (Finset.mem_univ i)
    have hRX : 0 ≤ S.maxWeight - sc.Xs := by rw [← h2]; exact sc.om1_nonneg _
    rw [h2] at h3
    nlinarith
  · push Not at hB
    have hterm : ∀ j, (ν j : ℝ) * (pr.V0.w j.succ + (sc.Z1 - pr.Za)) ≤
        (ν j : ℝ) * P.om1 sc.Z1 sc.Xs j.succ := by
      intro j
      by_cases hj : ν j = 0
      · simp [hj]
      · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have := P.scale_om1_ge_low heta sc (hB j hj)
        have := (P.scale_V0_w_le sc pr j.succ).2
        linarith
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
    simp only [mul_add, Finset.sum_add_distrib] at hsum
    obtain ⟨i, hi⟩ : ∃ i, ν i ≠ 0 := by
      by_contra h
      push Not at h
      exact hν0 (Finsupp.ext h)
    have h1 : (1 : ℝ) ≤ ∑ j, (ν j : ℝ) := by
      have : (1 : ℝ) ≤ ν i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hi
      exact this.trans (Finset.single_le_sum (f := fun j => (ν j : ℝ))
        (fun j _ => Nat.cast_nonneg _) (Finset.mem_univ i))
    have h2 : ∑ j, (ν j : ℝ) * (sc.Z1 - pr.Za) = (∑ j, (ν j : ℝ)) * (sc.Z1 - pr.Za) := by
      rw [Finset.sum_mul]
    have h3 : sc.Z1 - pr.Za ≤ (∑ j, (ν j : ℝ)) * (sc.Z1 - pr.Za) := by
      have : 0 ≤ sc.Z1 - pr.Za := by linarith
      nlinarith
    have heta' : P.eta = S.maxWeight - P.be1 := rfl
    linarith

theorem V1_equiv (hw : ∀ i, 0 < S.centre.w i) (heta : 0 < P.eta) {sc : P.ScaleData}
    (pr : P.ScalePair sc) :
    pr.V1.Equiv (P.splitCentre P.cu P.constantCoeff_cu (P.om1 sc.Z1 sc.Xs) sc.om1_nonneg) := by
  have key := P.scale_key heta pr
  have hA := P.scale_embA_mem pr.c0 pr.constantCoeff_c0 _ sc.om1_nonneg key
  have hB := P.scale_embA_mem P.cu P.constantCoeff_cu _ sc.om1_nonneg key
  have h0 := P.scale_om1_zero heta sc
  intro a
  apply le_antisymm
  · refine scale_ideal_le_of_mem (C := P.splitCentre P.cu P.constantCoeff_cu (P.om1 sc.Z1 sc.Xs)
      sc.om1_nonneg) (C' := pr.V1) rfl (fun s => ?_) a
    refine Fin.cases ?_ (fun i => ?_) s
    · have e : pr.V1.Y 0 = (X 0 - S.embA P.cu) - S.embA (pr.c0 - P.cu) := by
        simp only [ScalePair.V1, splitCentre, Fin.cons_zero, map_sub]
        ring
      have hY := (P.splitCentre P.cu P.constantCoeff_cu (P.om1 sc.Z1 sc.Xs) sc.om1_nonneg).Y_mem_ideal 0
      rw [e]
      refine Ideal.sub_mem _ ?_ ?_
      · simpa [splitCentre] using hY
      · simpa [splitCentre, h0] using hB
    · simpa [ScalePair.V1, splitCentre] using
        (P.splitCentre P.cu P.constantCoeff_cu (P.om1 sc.Z1 sc.Xs) sc.om1_nonneg).Y_mem_ideal i.succ
  · refine scale_ideal_le_of_mem (C := pr.V1) (C' := P.splitCentre P.cu P.constantCoeff_cu
      (P.om1 sc.Z1 sc.Xs) sc.om1_nonneg) rfl (fun s => ?_) a
    refine Fin.cases ?_ (fun i => ?_) s
    · have e : (P.splitCentre P.cu P.constantCoeff_cu (P.om1 sc.Z1 sc.Xs) sc.om1_nonneg).Y 0 =
          (X 0 - S.embA pr.c0) + S.embA (pr.c0 - P.cu) := by
        simp only [splitCentre, Fin.cons_zero, map_sub]
        ring
      have hY := pr.V1.Y_mem_ideal 0
      rw [e]
      refine Ideal.add_mem _ ?_ ?_
      · simpa [ScalePair.V1, splitCentre] using hY
      · simpa [ScalePair.V1, splitCentre, h0] using hA
    · simpa [ScalePair.V1, splitCentre] using pr.V1.Y_mem_ideal i.succ

open Classical in
theorem scale_weight_split (sc : P.ScaleData) (e : Fin (n + 2) →₀ ℕ) :
    exponentWeight (P.om1 sc.Z1 sc.Xs) e =
      ((∑ i ∈ Finset.univ.filter (fun i => ¬ P.IsLow sc.Z1 i), e i : ℕ) : ℝ) *
        (S.maxWeight - sc.Xs) +
      ∑ i ∈ Finset.univ.filter (fun i => P.IsLow sc.Z1 i), (e i : ℝ) * P.om1 sc.Z1 sc.Xs i := by
  unfold exponentWeight
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => P.IsLow sc.Z1 i), add_comm]
  congr 1
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [P.scale_om1_not_low (Finset.mem_filter.1 hi).2]

open Classical in
theorem scale_weight_diff (heta : 0 < P.eta) (sc : P.ScaleData) (pr : P.ScalePair sc)
    (e : Fin (n + 2) →₀ ℕ) :
    exponentWeight pr.V0.w e - exponentWeight (P.om1 sc.Z1 sc.Xs) e ≤
      sc.Xs * ((∑ i ∈ Finset.univ.filter (fun i => ¬ P.IsLow sc.Z1 i), e i : ℕ) : ℝ) -
        (sc.Z1 - pr.Za) * ((∑ i ∈ Finset.univ.filter (fun i => P.IsLow sc.Z1 i), e i : ℕ) : ℝ) := by
  unfold exponentWeight
  rw [← Finset.sum_sub_distrib,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => P.IsLow sc.Z1 i)]
  have h1 : ∑ i ∈ Finset.univ.filter (fun i => P.IsLow sc.Z1 i),
      ((e i : ℝ) * pr.V0.w i - (e i : ℝ) * P.om1 sc.Z1 sc.Xs i) ≤
      ∑ i ∈ Finset.univ.filter (fun i => P.IsLow sc.Z1 i), -((sc.Z1 - pr.Za) * (e i : ℝ)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hl := (Finset.mem_filter.1 hi).2
    have a1 := P.scale_om1_ge_low heta sc hl
    have a2 := (P.scale_V0_w_le sc pr i).2
    have a3 : (0 : ℝ) ≤ e i := Nat.cast_nonneg _
    nlinarith
  have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ P.IsLow sc.Z1 i),
      ((e i : ℝ) * pr.V0.w i - (e i : ℝ) * P.om1 sc.Z1 sc.Xs i) ≤
      ∑ i ∈ Finset.univ.filter (fun i => ¬ P.IsLow sc.Z1 i), sc.Xs * (e i : ℝ) := by
    refine Finset.sum_le_sum fun i hi => ?_
    rw [P.scale_om1_not_low (Finset.mem_filter.1 hi).2]
    have a2 := (P.scale_V0_w_le sc pr i).1
    have a3 : (0 : ℝ) ≤ e i := Nat.cast_nonneg _
    nlinarith
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at h1
  rw [← Finset.mul_sum] at h2
  rw [Nat.cast_sum, Nat.cast_sum]
  linarith

open Classical in

theorem exists_series_of_not_dominates (hw : ∀ i, 0 < S.centre.w i)
    (hG : ConditionG (n + 2) g.c p) (heta : 0 < P.eta) {sc : P.ScaleData} (pr : P.ScalePair sc)
    (h : ¬ S.Dominates pr.V1) :
    ∃ (Q : S.Ser) (φ : S.Ser ≃ₐ[S.k] S.Ser) (J : ℕ), (∀ i, φ (pr.V1.Y i) = X i) ∧
      pr.V1.value Q < S.ubar Q ∧ S.ubar Q ≤ pr.V0.value Q ∧ 1 ≤ J ∧
      ∀ e, coeff e (φ Q) ≠ 0 →
        pr.V1.value Q = ENNReal.ofReal (exponentWeight (P.om1 sc.Z1 sc.Xs) e) →
        (∑ i ∈ Finset.univ.filter (fun i => ¬ P.IsLow sc.Z1 i), e i) = J ∧
        ((∑ i ∈ Finset.univ.filter (fun i => P.IsLow sc.Z1 i), e i : ℕ) : ℝ) < 2 * J / P.constM := by
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable pr.V1.Y).1 pr.V1.isParameters
  have hφ0 : ∀ s, φ (pr.V0.Y s) = X s := hφ
  simp only [Setting.Dominates, not_forall] at h
  obtain ⟨a, ha, hle⟩ := h
  obtain ⟨Q, hQF, hQV⟩ := SetLike.not_le_iff_exists.1 hle
  have hw1 : pr.V1.w = P.om1 sc.Z1 sc.Xs := rfl
  obtain ⟨b, hb, hba⟩ : ∃ b, coeff b (φ Q) ≠ 0 ∧ exponentWeight pr.V1.w b < a := by
    by_contra hcon
    push Not at hcon
    exact hQV ((pr.V1.mem_ideal_iff hφ a Q).2 hcon)
  have hQ0 : φ Q ≠ 0 := by
    rintro h0
    rw [h0, map_zero] at hb
    exact hb rfl
  obtain ⟨b0, hb0, hmin⟩ := WeightedInitialForm.exists_min pr.V1.nonneg hQ0
  have hval : pr.V1.value Q = ENNReal.ofReal (exponentWeight pr.V1.w b0) := by
    rw [pr.V1.value_eq_iInf hφ]
    exact WeightedInitialForm.weightInf_eq hb0 hmin
  have hwb := WeightedInitialForm.exponentWeight_nonneg pr.V1.nonneg b
  have ha0 : 0 < a := lt_of_le_of_lt hwb hba
  have hlt1 : pr.V1.value Q < S.ubar Q := by
    rw [hval]
    have h1 : ENNReal.ofReal (exponentWeight pr.V1.w b0) < ENNReal.ofReal a :=
      (ENNReal.ofReal_lt_ofReal_iff ha0).2 (lt_of_le_of_lt (hmin b hb) hba)
    have h2 : ENNReal.ofReal a ≤ S.ubar Q := by
      have e : ENNReal.ofReal a = ((Real.toNNReal a : ℝ≥0) : ℝ≥0∞) := rfl
      rw [e]
      exact le_iSup₂ (f := fun (c : ℝ≥0) (_ : Q ∈ S.Fbar c) => (c : ℝ≥0∞)) (Real.toNNReal a)
        (by rwa [Real.coe_toNNReal a ha])
    exact lt_of_lt_of_le h1 h2
  have hle2 : S.ubar Q ≤ pr.V0.value Q :=
    scale_le_value_of_dominates (P.dominates_centreVCap pr.c0 pr.constantCoeff_c0 pr.dominates) Q
  have hinit : ∀ e, coeff e (φ Q) ≠ 0 →
      pr.V1.value Q = ENNReal.ofReal (exponentWeight (P.om1 sc.Z1 sc.Xs) e) →
      exponentWeight (P.om1 sc.Z1 sc.Xs) e < exponentWeight pr.V0.w e := by
    intro e he hve
    have h3 : pr.V0.value Q ≤ ENNReal.ofReal (exponentWeight pr.V0.w e) := by
      rw [pr.V0.value_eq_iInf hφ0]
      exact iInf₂_le e he
    have h4 : ENNReal.ofReal (exponentWeight (P.om1 sc.Z1 sc.Xs) e) <
        ENNReal.ofReal (exponentWeight pr.V0.w e) := by
      rw [← hve]
      exact lt_of_lt_of_le hlt1 (hle2.trans h3)
    exact (ENNReal.ofReal_lt_ofReal_iff'.1 h4).1
  obtain ⟨hgap1, hgap2⟩ := P.scale_Za_gap heta sc pr
  have hZ1pos := P.scale_Z1_pos heta sc
  have hX0 := P.scale_Xs_nonneg heta sc
  have hM1 := P.scale_one_le_constM
  have hMpos : 0 < P.constM := lt_of_lt_of_le one_pos hM1
  have hXM : sc.Xs * P.constM ≤ sc.Z1 := (le_div_iff₀ hMpos).1 sc.Xs_le

  have hJL : ∀ e, coeff e (φ Q) ≠ 0 →
      pr.V1.value Q = ENNReal.ofReal (exponentWeight (P.om1 sc.Z1 sc.Xs) e) →
      1 ≤ (∑ i ∈ Finset.univ.filter (fun i => ¬ P.IsLow sc.Z1 i), e i) ∧
      (sc.Z1 - pr.Za) * ((∑ i ∈ Finset.univ.filter (fun i => P.IsLow sc.Z1 i), e i : ℕ) : ℝ) <
        sc.Xs * ((∑ i ∈ Finset.univ.filter (fun i => ¬ P.IsLow sc.Z1 i), e i : ℕ) : ℝ) := by
    intro e he hve
    have h1 := hinit e he hve
    have h2 := P.scale_weight_diff heta sc pr e
    have h3 : (sc.Z1 - pr.Za) *
        ((∑ i ∈ Finset.univ.filter (fun i => P.IsLow sc.Z1 i), e i : ℕ) : ℝ) <
        sc.Xs * ((∑ i ∈ Finset.univ.filter (fun i => ¬ P.IsLow sc.Z1 i), e i : ℕ) : ℝ) := by
      linarith
    refine ⟨?_, h3⟩
    by_contra hJ
    push Not at hJ
    have hJ0 : (∑ i ∈ Finset.univ.filter (fun i => ¬ P.IsLow sc.Z1 i), e i) = 0 := by omega
    rw [hJ0, Nat.cast_zero, mul_zero] at h3
    have : 0 ≤ (sc.Z1 - pr.Za) *
        ((∑ i ∈ Finset.univ.filter (fun i => P.IsLow sc.Z1 i), e i : ℕ) : ℝ) :=
      mul_nonneg (by linarith) (Nat.cast_nonneg _)
    linarith
  have hb0init : pr.V1.value Q = ENNReal.ofReal (exponentWeight (P.om1 sc.Z1 sc.Xs) b0) := hval
  refine ⟨Q, φ, ∑ i ∈ Finset.univ.filter (fun i => ¬ P.IsLow sc.Z1 i), b0 i, hφ, hlt1, hle2,
    (hJL b0 hb0 hb0init).1, fun e he hve => ?_⟩

  have hJe : (∑ i ∈ Finset.univ.filter (fun i => ¬ P.IsLow sc.Z1 i), e i) =
      ∑ i ∈ Finset.univ.filter (fun i => ¬ P.IsLow sc.Z1 i), b0 i := by
    by_contra hne
    have hweq : exponentWeight (P.om1 sc.Z1 sc.Xs) e = exponentWeight (P.om1 sc.Z1 sc.Xs) b0 := by
      have := hve.symm.trans hb0init
      exact (ENNReal.ofReal_eq_ofReal_iff (WeightedInitialForm.exponentWeight_nonneg sc.om1_nonneg e)
        (WeightedInitialForm.exponentWeight_nonneg sc.om1_nonneg b0)).1 this
    rw [P.scale_weight_split sc e, P.scale_weight_split sc b0] at hweq
    set Je := (∑ i ∈ Finset.univ.filter (fun i => ¬ P.IsLow sc.Z1 i), e i) with hJedef
    set J0 := (∑ i ∈ Finset.univ.filter (fun i => ¬ P.IsLow sc.Z1 i), b0 i) with hJ0def
    have hD : ((Je : ℝ) - J0) ≠ 0 := by
      intro h0
      apply hne
      exact_mod_cast (sub_eq_zero.1 h0)
    have hDq : ((Je : ℚ) - J0) ≠ 0 := by
      intro h0
      apply hne
      exact_mod_cast (sub_eq_zero.1 h0)
    apply sc.not_mem_span
    have hmem : ∑ i ∈ Finset.univ.filter (fun i => P.IsLow sc.Z1 i),
        ((((b0 i : ℚ) - e i) / ((Je : ℚ) - J0) : ℚ) : ℝ) * P.om1 sc.Z1 sc.Xs i ∈
        Submodule.span ℚ ((fun l => P.om1 sc.Z1 sc.Xs l) '' {l | P.IsLow sc.Z1 l}) := by
      refine Submodule.sum_mem _ fun i hi => ?_
      rw [← Rat.smul_def]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i, (Finset.mem_filter.1 hi).2, rfl⟩)
    convert hmem using 1
    have e1 : ∑ i ∈ Finset.univ.filter (fun i => P.IsLow sc.Z1 i),
        ((((b0 i : ℚ) - e i) / ((Je : ℚ) - J0) : ℚ) : ℝ) * P.om1 sc.Z1 sc.Xs i =
        (∑ i ∈ Finset.univ.filter (fun i => P.IsLow sc.Z1 i), (b0 i : ℝ) * P.om1 sc.Z1 sc.Xs i -
          ∑ i ∈ Finset.univ.filter (fun i => P.IsLow sc.Z1 i), (e i : ℝ) * P.om1 sc.Z1 sc.Xs i) /
          ((Je : ℝ) - J0) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      field_simp
    rw [e1, eq_div_iff hD]
    linarith
  refine ⟨hJe, ?_⟩
  obtain ⟨-, hL⟩ := hJL e he hve
  rw [hJe] at hL
  set L := ((∑ i ∈ Finset.univ.filter (fun i => P.IsLow sc.Z1 i), e i : ℕ) : ℝ) with hLdef
  set J := ((∑ i ∈ Finset.univ.filter (fun i => ¬ P.IsLow sc.Z1 i), b0 i : ℕ) : ℝ) with hJdef
  have hL0 : 0 ≤ L := Nat.cast_nonneg _
  have hJ0 : 0 ≤ J := Nat.cast_nonneg _
  rw [lt_div_iff₀ hMpos]
  have k1 : 49 / 50 * sc.Z1 * L ≤ (sc.Z1 - pr.Za) * L := mul_le_mul_of_nonneg_right hgap1 hL0
  have k2 : sc.Xs * J * P.constM ≤ sc.Z1 * J := by nlinarith
  have k3 : 49 / 50 * sc.Z1 * L * P.constM < sc.Z1 * J := by nlinarith
  have k4 : 49 / 50 * (L * P.constM) < J := by
    have : sc.Z1 * (49 / 50 * (L * P.constM)) < sc.Z1 * J := by nlinarith
    exact lt_of_mul_lt_mul_left this hZ1pos.le
  nlinarith

end ProjectedData

end LimitLemma

end LargeCharacteristic

end
