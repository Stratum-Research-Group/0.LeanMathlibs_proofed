import Foliation.Curves.Local.Derivations.ValuedFieldChartDefinitions

namespace Foliation.Curves.Local.NormalModule

open Derivations

noncomputable section

theorem ereal_le_add {a b : ℝ} {x y : EReal} (hx : (a : EReal) ≤ x) (hy : (b : EReal) ≤ y) :
    ((a + b : ℝ) : EReal) ≤ x + y := by
  rw [EReal.coe_add]; exact add_le_add hx hy

theorem ereal_lt_add {a b : ℝ} {x y : EReal} (hx : (a : EReal) < x) (hy : (b : EReal) ≤ y) :
    ((a + b : ℝ) : EReal) < x + y := by
  induction x using EReal.rec with
  | bot => exact absurd hx (not_lt.mpr bot_le)
  | top =>
    induction y using EReal.rec with
    | bot => exact absurd hy (not_le.mpr (EReal.bot_lt_coe b))
    | top => rw [EReal.top_add_top]; exact EReal.coe_lt_top _
    | coe y => rw [EReal.top_add_coe]; exact EReal.coe_lt_top _
  | coe x =>
    induction y using EReal.rec with
    | bot => exact absurd hy (not_le.mpr (EReal.bot_lt_coe b))
    | top => rw [EReal.coe_add_top]; exact EReal.coe_lt_top _
    | coe y =>
      have h1 : a < x := by exact_mod_cast hx
      have h2 : b ≤ y := by exact_mod_cast hy
      exact_mod_cast (by linarith : a + b < x + y)

theorem ereal_sub_le {b c : ℝ} {x : EReal} (h : (b : EReal) ≤ x) :
    ((b - c : ℝ) : EReal) ≤ x - (c : EReal) := by
  rw [sub_eq_add_neg x, ← EReal.coe_neg, sub_eq_add_neg b]
  exact ereal_le_add h le_rfl

def denseExponentSeq (M s0 : ℝ) (l : ℕ) : ℝ := M + l * s0

def denseExponentSeqMin (c2 : ℕ) (M s0 : ℝ) : ℝ := M + min 0 (((c2 : ℝ) - 1) * s0)

def lossBound (c2 : ℕ) (s0 C etaF : ℝ) : ℝ := 3 * C + etaF + 2 * c2 * |s0|

def thresholdExponent (c2 : ℕ) (M s0 C σ : ℝ) : ℝ := M - 2 * c2 * |s0| - 2 * C - σ

def errorExponent (c2 : ℕ) (M s0 C σ : ℝ) (i q : ℕ) : ℝ :=
  denseExponentSeq M s0 q - denseExponentSeq M s0 i + denseExponentSeqMin c2 M s0 - 2 * C - σ

def gapBound (c2 : ℕ) (s0 : ℝ) : ℝ := (c2 + 1) * |s0| + 1

def finMin (c2 : ℕ) (hc2 : 1 ≤ c2) (mg : Fin c2 → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hc2⟩, Finset.mem_univ _⟩ mg

theorem denseExponentSeqMin_le_denseExponentSeq (c2 : ℕ) (M s0 : ℝ) (l : ℕ) (hl : l < c2) :
    denseExponentSeqMin c2 M s0 ≤ denseExponentSeq M s0 l := by
  unfold denseExponentSeqMin denseExponentSeq
  have hl' : (l : ℝ) + 1 ≤ c2 := by exact_mod_cast hl
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  rcases le_or_gt 0 s0 with h | h
  · have : min 0 (((c2 : ℝ) - 1) * s0) ≤ 0 := min_le_left _ _
    nlinarith
  · have : min 0 (((c2 : ℝ) - 1) * s0) ≤ ((c2 : ℝ) - 1) * s0 := min_le_right _ _
    nlinarith

theorem exists_denseExponentSeq_eq_denseExponentSeqMin (c2 : ℕ) (hc2 : 1 ≤ c2) (M s0 : ℝ) :
    ∃ l, l < c2 ∧ denseExponentSeq M s0 l = denseExponentSeqMin c2 M s0 := by
  unfold denseExponentSeqMin denseExponentSeq
  have hc : (1 : ℝ) ≤ c2 := by exact_mod_cast hc2
  rcases le_or_gt 0 s0 with h | h
  · refine ⟨0, by omega, ?_⟩
    rw [min_eq_left (mul_nonneg (by linarith) h)]; simp
  · refine ⟨c2 - 1, by omega, ?_⟩
    have h' : ((c2 : ℝ) - 1) * s0 ≤ 0 := by nlinarith
    rw [min_eq_right h', Nat.cast_sub hc2]; push_cast; ring

theorem sub_mul_abs_le_denseExponentSeqMin (c2 : ℕ) (hc2 : 1 ≤ c2) (M s0 : ℝ) :
    M - ((c2 : ℝ) - 1) * |s0| ≤ denseExponentSeqMin c2 M s0 ∧ M - c2 * |s0| ≤ denseExponentSeqMin c2 M s0 := by
  have hc : (1 : ℝ) ≤ c2 := by exact_mod_cast hc2
  have ha := abs_nonneg s0
  have h1 := neg_abs_le s0
  have key : -(((c2 : ℝ) - 1) * |s0|) ≤ min 0 (((c2 : ℝ) - 1) * s0) :=
    le_min (by nlinarith) (by nlinarith)
  unfold denseExponentSeqMin
  constructor <;> nlinarith

theorem abs_denseExponentSeq_sub_le (c2 : ℕ) (M s0 : ℝ) (i q : ℕ) (hi : i < c2) (hq : q < c2) :
    |denseExponentSeq M s0 q - denseExponentSeq M s0 i| ≤ ((c2 : ℝ) - 1) * |s0| ∧ |denseExponentSeq M s0 q - denseExponentSeq M s0 i| ≤ c2 * |s0| := by
  unfold denseExponentSeq
  have hq' : (q : ℝ) + 1 ≤ c2 := by exact_mod_cast hq
  have hi' : (i : ℝ) + 1 ≤ c2 := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have e : M + q * s0 - (M + i * s0) = ((q : ℝ) - i) * s0 := by ring
  rw [e, abs_mul]
  have h1 : |(q : ℝ) - i| ≤ (c2 : ℝ) - 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have ha := abs_nonneg s0
  have hb := abs_nonneg ((q : ℝ) - i)
  constructor <;> nlinarith

theorem sub_lossBound_le_thresholdExponent (c2 : ℕ) (M s0 C σ etaF : ℝ) (hC : 0 ≤ C) (hσ : σ ≤ etaF) :
    M - lossBound c2 s0 C etaF ≤ thresholdExponent c2 M s0 C σ := by
  unfold lossBound thresholdExponent; linarith

theorem thresholdExponent_denseExponentSeq_errorExponent_mem (Γ : AddSubgroup ℝ) (c2 : ℕ) (M s0 C σ : ℝ) (hM : M ∈ Γ) (hs0 : s0 ∈ Γ)
    (hC : C ∈ Γ) (hσ : σ ∈ Γ) :
    thresholdExponent c2 M s0 C σ ∈ Γ ∧ (∀ l : ℕ, denseExponentSeq M s0 l ∈ Γ) ∧ denseExponentSeqMin c2 M s0 ∈ Γ ∧
      ∀ i q : ℕ, errorExponent c2 M s0 C σ i q ∈ Γ := by
  have hmul : ∀ (n : ℕ) (x : ℝ), x ∈ Γ → (n : ℝ) * x ∈ Γ := fun n x hx => by
    rw [← nsmul_eq_mul]; exact Γ.nsmul_mem hx n
  have habs : |s0| ∈ Γ := by
    rcases abs_choice s0 with h | h <;> rw [h]
    · exact hs0
    · exact Γ.neg_mem hs0
  have h2C : 2 * C ∈ Γ := by simpa using hmul 2 C hC
  have hrho : ∀ l : ℕ, denseExponentSeq M s0 l ∈ Γ := fun l => Γ.add_mem hM (hmul l s0 hs0)
  have hmin : denseExponentSeqMin c2 M s0 ∈ Γ := by
    unfold denseExponentSeqMin
    refine Γ.add_mem hM ?_
    rcases min_choice (0 : ℝ) (((c2 : ℝ) - 1) * s0) with h | h <;> rw [h]
    · exact Γ.zero_mem
    · rw [sub_mul, one_mul]; exact Γ.sub_mem (hmul c2 s0 hs0) hs0
  refine ⟨?_, hrho, hmin, fun i q => ?_⟩
  · unfold thresholdExponent
    have : 2 * (c2 : ℝ) * |s0| = ((2 * c2 : ℕ) : ℝ) * |s0| := by push_cast; ring
    rw [this]
    exact Γ.sub_mem (Γ.sub_mem (Γ.sub_mem hM (hmul _ _ habs)) h2C) hσ
  · unfold errorExponent
    exact Γ.sub_mem (Γ.sub_mem (Γ.add_mem (Γ.sub_mem (hrho q) (hrho i)) hmin) h2C) hσ

theorem exists_nat_mul_abs_eq_expanded (c2 : ℕ) (M s0 C σ : ℝ) (i q : ℕ) (hi : i < c2) (hq : q < c2) :
    ∃ k : ℕ, 2 ≤ k ∧ ((M + q*s0) - (M + i*s0) + (M + min 0 (((c2:ℝ)-1)*s0)) - 2*C - σ)
      - (M - 2*c2*|s0| - 2*C - σ) = k*|s0| := by
  have hc : (i : ℝ) + 1 ≤ c2 := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rcases le_or_gt 0 s0 with h | h
  · refine ⟨q + 2 * c2 - i, by omega, ?_⟩
    rw [abs_of_nonneg h, min_eq_left (mul_nonneg (by linarith) h), Nat.cast_sub (by omega)]
    push_cast; ring
  · refine ⟨i + c2 + 1 - q, by omega, ?_⟩
    have h' : ((c2 : ℝ) - 1) * s0 ≤ 0 := by nlinarith
    rw [abs_of_neg h, min_eq_right h', Nat.cast_sub (by omega)]
    push_cast; ring

theorem errorExponent_sub_thresholdExponent_eq_nat_mul_abs (c2 : ℕ) (M s0 C σ : ℝ) (i q : ℕ) (hi : i < c2) (hq : q < c2) :
    ∃ k : ℕ, 2 ≤ k ∧ errorExponent c2 M s0 C σ i q - thresholdExponent c2 M s0 C σ = k * |s0| := by
  unfold errorExponent thresholdExponent denseExponentSeq denseExponentSeqMin
  exact exists_nat_mul_abs_eq_expanded c2 M s0 C σ i q hi hq

theorem errorExponent_eq_and_sub_thresholdExponent_eq (c2 : ℕ) (M s0 C σ : ℝ) (i q : ℕ) :
    errorExponent c2 M s0 C σ i q = M + ((q : ℝ) - i) * s0 + min 0 (((c2 : ℝ) - 1) * s0) - 2 * C - σ ∧
    errorExponent c2 M s0 C σ i q - thresholdExponent c2 M s0 C σ
      = ((q : ℝ) - i) * s0 + min 0 (((c2 : ℝ) - 1) * s0) + 2 * c2 * |s0| := by
  unfold errorExponent thresholdExponent denseExponentSeq denseExponentSeqMin
  constructor <;> ring

theorem denseExponentSeq_sub_denseExponentSeq_eq (M s0 : ℝ) (i q : ℕ) :
    denseExponentSeq M s0 q - denseExponentSeq M s0 i = ((q : ℤ) - i : ℤ) * s0 ∧
    denseExponentSeq M s0 q - denseExponentSeq M s0 i = s0 + ((q : ℝ) - i - 1) * s0 := by
  unfold denseExponentSeq
  constructor
  · push_cast; ring
  · ring

theorem denseExponentSeq_sub_denseExponentSeqMin_nonneg (c2 : ℕ) (M s0 C : ℝ) (q : ℕ) (hq : q < c2) :
    (denseExponentSeq M s0 q - C) - (denseExponentSeqMin c2 M s0 - C) = denseExponentSeq M s0 q - denseExponentSeqMin c2 M s0 ∧
    0 ≤ denseExponentSeq M s0 q - denseExponentSeqMin c2 M s0 := by
  exact ⟨by ring, by linarith [denseExponentSeqMin_le_denseExponentSeq c2 M s0 q hq]⟩

theorem ereal_sub_le_add_of_le (nf phth : EReal) (lo etaF : ℝ) (hf : (lo : EReal) ≤ nf)
    (hth : ((-etaF : ℝ) : EReal) ≤ phth) : ((lo - etaF : ℝ) : EReal) ≤ nf + phth := by
  rw [sub_eq_add_neg]; exact ereal_le_add hf hth

theorem ereal_neg_sub_le_add (nf phth : EReal) (C etaF : ℝ) (hf : ((-C : ℝ) : EReal) ≤ nf)
    (hth : ((-etaF : ℝ) : EReal) ≤ phth) : ((-C - etaF : ℝ) : EReal) ≤ nf + phth :=
  ereal_sub_le_add_of_le nf phth (-C) etaF hf hth

theorem ereal_denseExponentSeqMin_sub_le_add (c2 : ℕ) (M s0 C etaF : ℝ) (nf phth : EReal)
    (hf : ((denseExponentSeqMin c2 M s0 - C : ℝ) : EReal) ≤ nf) (hth : ((-etaF : ℝ) : EReal) ≤ phth) :
    ((denseExponentSeqMin c2 M s0 - C - etaF : ℝ) : EReal) ≤ nf + phth :=
  ereal_sub_le_add_of_le nf phth (denseExponentSeqMin c2 M s0 - C) etaF hf hth

theorem denseExponentSeqMin_sub_add_neg (c2 : ℕ) (M s0 C σ : ℝ) :
    (denseExponentSeqMin c2 M s0 - C) + (-σ) = denseExponentSeqMin c2 M s0 - C - σ := by
  ring

theorem ereal_sub_lt_of_lt_of_add_le (nza phth nth ndf : EReal) (rhoi rhom etaF C : ℝ) (hza : (rhoi : EReal) < nza)
    (hth : ((-etaF : ℝ) : EReal) ≤ phth) (hphi : nza + phth ≤ nth) (hdf : ((-C : ℝ) : EReal) ≤ ndf)
    (hm : rhom ≤ rhoi) :
    ((rhoi - etaF : ℝ) : EReal) < nth ∧ ((rhom - etaF - C : ℝ) : EReal) < nth + ndf := by
  have h1 : ((rhoi - etaF : ℝ) : EReal) < nth := by
    have := ereal_lt_add hza hth
    rw [← sub_eq_add_neg] at this
    exact lt_of_lt_of_le this hphi
  refine ⟨h1, ?_⟩
  have h2 := ereal_lt_add h1 hdf
  refine lt_of_le_of_lt ?_ h2
  exact EReal.coe_le_coe_iff.mpr (by linarith)

theorem denseExponentSeq_sub_denseExponentSeqMin_sub_eq_add (c2 : ℕ) (M s0 C σ : ℝ) (q' : ℕ) (hq' : q' < c2) (hC : 0 ≤ C) (hσ : 0 ≤ σ) :
    (denseExponentSeq M s0 q' - C) - (denseExponentSeqMin c2 M s0 - 2 * C - σ) = (denseExponentSeq M s0 q' - denseExponentSeqMin c2 M s0) + C + σ ∧
    (denseExponentSeq M s0 q' - σ - C - C) - (denseExponentSeqMin c2 M s0 - 2 * C - σ) = denseExponentSeq M s0 q' - denseExponentSeqMin c2 M s0 ∧
    denseExponentSeqMin c2 M s0 - 2 * C - σ ≤ denseExponentSeq M s0 q' - C ∧
    denseExponentSeqMin c2 M s0 - 2 * C - σ ≤ denseExponentSeq M s0 q' - σ - C - C := by
  have := denseExponentSeqMin_le_denseExponentSeq c2 M s0 q' hq'
  refine ⟨by ring, by ring, by linarith, by linarith⟩

theorem sub_lossBound_le_denseExponentSeqMin_sub (c2 : ℕ) (hc2 : 1 ≤ c2) (M s0 C σ etaF : ℝ) (hC : 0 ≤ C) (hσ : σ ≤ etaF) :
    M - lossBound c2 s0 C etaF ≤ denseExponentSeqMin c2 M s0 - 2 * C - σ ∧
    M - lossBound c2 s0 C etaF ≤ denseExponentSeqMin c2 M s0 - etaF - C := by
  have h := (sub_mul_abs_le_denseExponentSeqMin c2 hc2 M s0).2
  have hp : 0 ≤ (c2 : ℝ) * |s0| := mul_nonneg (Nat.cast_nonneg c2) (abs_nonneg s0)
  unfold lossBound
  constructor <;> linarith

theorem one_le_gapBound_and_mul_abs_lt (c2 : ℕ) (s0 : ℝ) :
    1 ≤ gapBound c2 s0 ∧ 0 < gapBound c2 s0 ∧ (c2 : ℝ) * |s0| < gapBound c2 s0 := by
  unfold gapBound
  have hp : 0 ≤ (c2 : ℝ) * |s0| := mul_nonneg (Nat.cast_nonneg c2) (abs_nonneg s0)
  have ha := abs_nonneg s0
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem abs_mul_le_and_lt_min_gapBound (c2 : ℕ) (s0 MC1 : ℝ) (i q : ℕ) (hi : i < c2) (hq : q < c2)
    (h : (c2 : ℝ) * |s0| < MC1) :
    |((q : ℝ) - i - 1) * s0| ≤ c2 * |s0| ∧ (c2 : ℝ) * |s0| < min (gapBound c2 s0) MC1 ∧
    0 < ((q : ℝ) - i - 1) * s0 + min (gapBound c2 s0) MC1 := by
  have hq' : (q : ℝ) + 1 ≤ c2 := by exact_mod_cast hq
  have hi' : (i : ℝ) + 1 ≤ c2 := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h1 : |(q : ℝ) - i - 1| ≤ c2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have ha := abs_nonneg s0
  have hA : |((q : ℝ) - i - 1) * s0| ≤ c2 * |s0| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right h1 ha
  have hB : (c2 : ℝ) * |s0| < min (gapBound c2 s0) MC1 := lt_min (one_le_gapBound_and_mul_abs_lt c2 s0).2.2 h
  refine ⟨hA, hB, ?_⟩
  have := neg_abs_le (((q : ℝ) - i - 1) * s0)
  linarith

theorem natCast_sub_fin_pos {c2 : ℕ} (q : Fin c2) : (0 : ℝ) < (c2 : ℝ) - q := by
  have h : ((q : ℕ) : ℝ) < c2 := by exact_mod_cast q.isLt
  linarith

theorem natCast_sub_fin_pos_ereal {c2 : ℕ} (q : Fin c2) : (0 : EReal) < (((c2 : ℝ) - q : ℝ) : EReal) :=
  EReal.coe_pos.mpr (natCast_sub_fin_pos q)

def newtonSlope (c2 : ℕ) (v : Fin c2 → EReal) : EReal := ⨅ q : Fin c2, v q / (((c2 : ℝ) - q : ℝ) : EReal)

theorem newtonSlope_eq_top_iff (c2 : ℕ) (v : Fin c2 → EReal) : newtonSlope c2 v = ⊤ ↔ ∀ q, v q = ⊤ := by
  unfold newtonSlope
  rw [iInf_eq_top]
  refine forall_congr' fun q => ⟨fun h => ?_, fun h => ?_⟩
  · have e := EReal.div_mul_cancel (a := v q) (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
      (ne_of_gt (natCast_sub_fin_pos_ereal q))
    rw [h, EReal.top_mul_of_pos (natCast_sub_fin_pos_ereal q)] at e
    exact e.symm
  · rw [h]; exact EReal.top_div_of_pos_ne_top (natCast_sub_fin_pos_ereal q) (EReal.coe_ne_top _)

theorem mul_le_of_le_newtonSlope (c2 : ℕ) (v : Fin c2 → EReal) (s0 : ℝ) (hs : (s0 : EReal) ≤ newtonSlope c2 v)
    (q : Fin c2) : ((((c2 : ℝ) - q) * s0 : ℝ) : EReal) ≤ v q ∧
    0 ≤ v q + ((-(((c2 : ℝ) - q) * s0) : ℝ) : EReal) := by
  have h1 : (s0 : EReal) ≤ v q / (((c2 : ℝ) - q : ℝ) : EReal) := le_trans hs (iInf_le _ q)
  rw [EReal.le_div_iff_mul_le (natCast_sub_fin_pos_ereal q) (EReal.coe_ne_top _), ← EReal.coe_mul] at h1
  have h2 : ((((c2 : ℝ) - q) * s0 : ℝ) : EReal) ≤ v q := by rw [mul_comm]; exact h1
  refine ⟨h2, ?_⟩
  have := ereal_le_add h2 (le_refl (((-(((c2 : ℝ) - q) * s0)) : ℝ) : EReal))
  rw [add_neg_cancel, EReal.coe_zero] at this
  exact this

theorem exists_eq_mul_iff_newtonSlope_eq (c2 : ℕ) (v : Fin c2 → EReal) (s0 : ℝ) (hs : (s0 : EReal) ≤ newtonSlope c2 v) :
    (∃ q : Fin c2, v q = ((((c2 : ℝ) - q) * s0 : ℝ) : EReal)) ↔ newtonSlope c2 v = s0 := by
  constructor
  · rintro ⟨q, hq⟩
    refine le_antisymm ?_ hs
    refine le_trans (iInf_le _ q) ?_
    rw [hq, ← EReal.coe_div]
    exact EReal.coe_le_coe_iff.mpr (le_of_eq (by field_simp [ne_of_gt (natCast_sub_fin_pos q)]))
  · intro h
    rcases isEmpty_or_nonempty (Fin c2) with he | hne
    · exfalso
      have : newtonSlope c2 v = ⊤ := by unfold newtonSlope; exact iInf_of_empty _
      rw [this] at h; exact EReal.coe_ne_top s0 h.symm
    · obtain ⟨q, hq⟩ := exists_eq_ciInf_of_finite (f := fun q : Fin c2 => v q / (((c2 : ℝ) - q : ℝ) : EReal))
      refine ⟨q, ?_⟩
      have hq' : v q / (((c2 : ℝ) - q : ℝ) : EReal) = s0 := by rw [hq]; exact h
      have e := EReal.div_mul_cancel (a := v q) (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
        (ne_of_gt (natCast_sub_fin_pos_ereal q))
      rw [hq', ← EReal.coe_mul] at e
      rw [← e, mul_comm]

theorem forall_mul_lt_iff_lt_newtonSlope (c2 : ℕ) (v : Fin c2 → EReal) (s0 : ℝ) :
    (∀ q : Fin c2, ((((c2 : ℝ) - q) * s0 : ℝ) : EReal) < v q) ↔ (s0 : EReal) < newtonSlope c2 v := by
  constructor
  · intro h
    rcases isEmpty_or_nonempty (Fin c2) with he | hne
    · have : newtonSlope c2 v = ⊤ := by unfold newtonSlope; exact iInf_of_empty _
      rw [this]; exact EReal.coe_lt_top s0
    · obtain ⟨q, hq⟩ := exists_eq_ciInf_of_finite (f := fun q : Fin c2 => v q / (((c2 : ℝ) - q : ℝ) : EReal))
      unfold newtonSlope
      rw [← hq, EReal.lt_div_iff (natCast_sub_fin_pos_ereal q) (EReal.coe_ne_top _), ← EReal.coe_mul, mul_comm]
      exact h q
  · intro h q
    have h1 : (s0 : EReal) < v q / (((c2 : ℝ) - q : ℝ) : EReal) := lt_of_lt_of_le h (iInf_le _ q)
    rw [EReal.lt_div_iff (natCast_sub_fin_pos_ereal q) (EReal.coe_ne_top _), ← EReal.coe_mul, mul_comm] at h1
    exact h1

section Val

variable {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω]

theorem nu_eq_neg_log_norm {a : Ω} (h : a ≠ 0) : addVal a = ((-Real.log ‖a‖ : ℝ) : EReal) := by
  unfold addVal; rw [if_neg h]

theorem nu_zero : addVal (0 : Ω) = ⊤ := by
  unfold addVal; rw [if_pos rfl]

theorem nu_ne_bot (a : Ω) : addVal a ≠ ⊥ := by
  by_cases h : a = 0
  · rw [h, nu_zero]; exact top_ne_bot
  · rw [nu_eq_neg_log_norm h]; exact EReal.coe_ne_bot _

theorem nu_neg (a : Ω) : addVal (-a) = addVal a := by
  by_cases h : a = 0
  · rw [h, neg_zero]
  · rw [nu_eq_neg_log_norm h, nu_eq_neg_log_norm (neg_ne_zero.mpr h), norm_neg]

theorem min_nu_le_nu_add (a b : Ω) : min (addVal a) (addVal b) ≤ addVal (a + b) := by
  by_cases ha : a = 0
  · rw [ha, zero_add, nu_zero]; exact min_le_right _ _
  by_cases hb : b = 0
  · rw [hb, add_zero, nu_zero]; exact min_le_left _ _
  by_cases hab : a + b = 0
  · rw [hab, nu_zero]; exact le_top
  rw [nu_eq_neg_log_norm ha, nu_eq_neg_log_norm hb, nu_eq_neg_log_norm hab]
  have hpa : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hpb : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hpab : 0 < ‖a + b‖ := norm_pos_iff.mpr hab
  have hm := IsUltrametricDist.norm_add_le_max a b
  rcases le_total ‖a‖ ‖b‖ with h | h
  · rw [max_eq_right h] at hm
    have := Real.log_le_log hpab hm
    exact le_trans (min_le_right _ _) (EReal.coe_le_coe_iff.mpr (by linarith))
  · rw [max_eq_left h] at hm
    have := Real.log_le_log hpab hm
    exact le_trans (min_le_left _ _) (EReal.coe_le_coe_iff.mpr (by linarith))

theorem nu_mul (a b : Ω) : addVal (a * b) = addVal a + addVal b := by
  by_cases ha : a = 0
  · rw [ha, zero_mul, nu_zero, EReal.top_add_of_ne_bot (nu_ne_bot b)]
  by_cases hb : b = 0
  · rw [hb, mul_zero, nu_zero, EReal.add_top_of_ne_bot (nu_ne_bot a)]
  rw [nu_eq_neg_log_norm ha, nu_eq_neg_log_norm hb, nu_eq_neg_log_norm (mul_ne_zero ha hb), norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb), ← EReal.coe_add]
  congr 1; ring

theorem le_nu_sum {ι : Type*} (s : Finset ι) (f : ι → Ω) (c : EReal) (h : ∀ i ∈ s, c ≤ addVal (f i)) :
    c ≤ addVal (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, nu_zero]; exact le_top
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact le_trans (le_min (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) (min_nu_le_nu_add _ _)

theorem le_nu_add {a b : Ω} {c : EReal} (ha : c ≤ addVal a) (hb : c ≤ addVal b) : c ≤ addVal (a + b) :=
  le_trans (le_min ha hb) (min_nu_le_nu_add a b)

theorem lt_nu_add {a b : Ω} {c : EReal} (ha : c < addVal a) (hb : c < addVal b) : c < addVal (a + b) :=
  lt_of_lt_of_le (lt_min ha hb) (min_nu_le_nu_add a b)

theorem lt_nu_sum {ι : Type*} (s : Finset ι) (f : ι → Ω) (c : EReal) (hc : c ≠ ⊤)
    (h : ∀ i ∈ s, c < addVal (f i)) : c < addVal (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, nu_zero]; exact lt_top_iff_ne_top.mpr hc
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact lt_nu_add (h j (Finset.mem_insert_self j s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem pos_nu_mul_add_add (c2 : ℕ) (s0 MC1 : ℝ) (i q : ℕ) (hi : i < c2) (hq : q < c2)
    (h : (c2 : ℝ) * |s0| < MC1) (xg e1 e2 e3 : Ω) (hxg : addVal xg = ((((q : ℝ) - i - 1) * s0 : ℝ) : EReal))
    (h1 : (MC1 : EReal) ≤ addVal e1) (h2 : (MC1 : EReal) ≤ addVal e2) (h3 : (gapBound c2 s0 : EReal) < addVal e3) :
    0 < addVal (xg * (e1 + e2 + e3)) := by
  have hs := abs_mul_le_and_lt_min_gapBound c2 s0 MC1 i q hi hq h
  set m := min (gapBound c2 s0) MC1 with hm
  have h1' : (m : EReal) ≤ addVal e1 := le_trans (EReal.coe_le_coe_iff.mpr (min_le_right _ _)) h1
  have h2' : (m : EReal) ≤ addVal e2 := le_trans (EReal.coe_le_coe_iff.mpr (min_le_right _ _)) h2
  have h3' : (m : EReal) ≤ addVal e3 := le_trans (EReal.coe_le_coe_iff.mpr (min_le_left _ _)) h3.le
  have hsum : (m : EReal) ≤ addVal (e1 + e2 + e3) := le_nu_add (le_nu_add h1' h2') h3'
  rw [nu_mul]
  have := ereal_le_add (le_of_eq hxg.symm) hsum
  exact lt_of_lt_of_le (EReal.coe_pos.mpr hs.2.2) this

theorem le_nu_of_solved_system (c2 : ℕ) (G Dz ell err zeta : Fin c2 → Ω) (H : Fin c2 → Fin c2 → Ω) (xs0 : Ω)
    (phi s0 M C1 Ns mgmin : ℝ) (phiL0 : EReal) (mg : Fin c2 → ℝ)
    (hstar : ∀ i, Dz i = G i + xs0 * ∑ q, H i q * zeta q - ell i * zeta i + err i)
    (hxs0 : addVal xs0 = s0) (hDz : ∀ i, ((phi + mg i : ℝ) : EReal) ≤ addVal (Dz i))
    (hH : ∀ i q, 0 ≤ addVal (H i q)) (hzeta : ∀ q, addVal (zeta q) = mg q)
    (hell : ∀ i, phiL0 ≤ addVal (ell i)) (hphi : (phi : EReal) ≤ phiL0)
    (herr : ∀ i, (Ns : EReal) ≤ addVal (err i)) (hNs : M - C1 ≤ Ns) (hmg : ∀ q, mgmin ≤ mg q) (i : Fin c2) :
    ((min (min phi s0 + mgmin) (M - C1) : ℝ) : EReal) ≤ addVal (G i) := by
  set b := min (min phi s0 + mgmin) (M - C1) with hb
  have hb1 : b ≤ min phi s0 + mgmin := min_le_left _ _
  have hb2 : b ≤ M - C1 := min_le_right _ _
  have hm1 := min_le_left phi s0
  have hm2 := min_le_right phi s0
  have hG : G i = Dz i + -(xs0 * ∑ q, H i q * zeta q) + ell i * zeta i + -(err i) := by
    rw [hstar i]; ring
  rw [hG]
  refine le_nu_add (le_nu_add (le_nu_add ?_ ?_) ?_) ?_
  · exact le_trans (EReal.coe_le_coe_iff.mpr (by linarith [hmg i])) (hDz i)
  · rw [nu_neg, nu_mul, hxs0]
    have hS : (mgmin : EReal) ≤ addVal (∑ q, H i q * zeta q) := by
      refine le_nu_sum _ _ _ fun q _ => ?_
      rw [nu_mul, hzeta q]
      have := ereal_le_add (show ((0 : ℝ) : EReal) ≤ addVal (H i q) by rw [EReal.coe_zero]; exact hH i q) (le_refl ((mg q : ℝ) : EReal))
      rw [zero_add] at this
      exact le_trans (EReal.coe_le_coe_iff.mpr (hmg q)) this
    have := ereal_le_add (le_refl (s0 : EReal)) hS
    exact le_trans (EReal.coe_le_coe_iff.mpr (by linarith)) this
  · rw [nu_mul, hzeta i]
    have := ereal_le_add (le_trans hphi (hell i)) (le_refl ((mg i : ℝ) : EReal))
    exact le_trans (EReal.coe_le_coe_iff.mpr (by linarith [hmg i])) this
  · rw [nu_neg]
    exact le_trans (EReal.coe_le_coe_iff.mpr (by linarith)) (herr i)

theorem le_nu_of_solved_system_finMin (c2 : ℕ) (hc2 : 1 ≤ c2) (G Dz ell err zeta : Fin c2 → Ω) (H : Fin c2 → Fin c2 → Ω)
    (xs0 : Ω) (phi s0 M C1 Ns : ℝ) (phiL0 : EReal) (mg : Fin c2 → ℝ)
    (hstar : ∀ i, Dz i = G i + xs0 * ∑ q, H i q * zeta q - ell i * zeta i + err i)
    (hxs0 : addVal xs0 = s0) (hDz : ∀ i, ((phi + mg i : ℝ) : EReal) ≤ addVal (Dz i))
    (hH : ∀ i q, 0 ≤ addVal (H i q)) (hzeta : ∀ q, addVal (zeta q) = mg q)
    (hell : ∀ i, phiL0 ≤ addVal (ell i)) (hphi : (phi : EReal) ≤ phiL0)
    (herr : ∀ i, (Ns : EReal) ≤ addVal (err i)) (hNs : M - C1 ≤ Ns) (i : Fin c2) :
    ((min (min phi s0 + finMin c2 hc2 mg) (M - C1) : ℝ)
      : EReal) ≤ addVal (G i) := by
  exact le_nu_of_solved_system c2 G Dz ell err zeta H xs0 phi s0 M C1 Ns (finMin c2 hc2 mg) phiL0 mg hstar hxs0 hDz
    hH hzeta hell hphi herr hNs (fun q => Finset.inf'_le _ (Finset.mem_univ q)) i

theorem lt_of_max_lt_constants (M rho0 e C etaF σ : ℝ) (hM : max rho0 (|e| + C + etaF + 1) < M) (hσ0 : 0 ≤ σ)
    (hσ : σ ≤ etaF) :
    rho0 < M ∧ e < M - C - etaF ∧ e < M - C - σ ∧ 0 < M - e - C - σ ∧ 0 < M - e - C := by
  rw [max_lt_iff] at hM
  have := le_abs_self e
  refine ⟨hM.1, by linarith, by linarith, by linarith, by linarith⟩

theorem ereal_sub_lt_of_lt_add (nza phD nDza : EReal) (M C etaF : ℝ) (hza : (M : EReal) < nza)
    (hph : ((-C - etaF : ℝ) : EReal) ≤ phD) (h : nza + phD ≤ nDza) :
    ((M - C - etaF : ℝ) : EReal) < nDza := by
  have := ereal_lt_add hza hph
  have e : M + (-C - etaF) = M - C - etaF := by ring
  rw [e] at this
  exact lt_of_lt_of_le this h

theorem nu_add_eq_iff_of_lt_nu (a b : Ω) (e : ℝ) (hb : (e : EReal) < addVal b) : addVal (a + b) = e ↔ addVal a = e := by
  have hab := min_nu_le_nu_add a b
  have ha' : min (addVal (a + b)) (addVal (-b)) ≤ addVal a := by
    have := min_nu_le_nu_add (a + b) (-b); rwa [add_neg_cancel_right] at this
  rw [nu_neg] at ha'
  constructor
  · intro h
    rw [h] at ha'
    have h1 : (e : EReal) ≤ addVal a := le_trans (le_min le_rfl hb.le) ha'
    rcases h1.lt_or_eq with h2 | h2
    · exfalso
      have := lt_of_lt_of_le (lt_min h2 hb) hab
      rw [h] at this; exact lt_irrefl _ this
    · exact h2.symm
  · intro h
    rw [h] at hab ha'
    have h1 : (e : EReal) ≤ addVal (a + b) := le_trans (le_min le_rfl hb.le) hab
    rcases h1.lt_or_eq with h2 | h2
    · exfalso; exact lt_irrefl _ (lt_of_lt_of_le (lt_min h2 hb) ha')
    · exact h2.symm

theorem le_nu_add_of_lt_of_le (a b : Ω) (e : ℝ) (hb : (e : EReal) < addVal b) (ha : (e : EReal) ≤ addVal a) :
    (e : EReal) ≤ addVal (a + b) := by
  exact le_nu_add ha hb.le

theorem pos_add_and_lt_of_const_lt (Λ0 cT c0 N : ℝ) (hcT : cT ≤ 0) (hc0 : c0 ≤ 0) (hN : max Λ0 0 - cT - c0 + 1 < N) :
    0 < N + cT ∧ Λ0 < N + cT + c0 := by
  have h1 := le_max_left Λ0 0
  have h2 := le_max_right Λ0 0
  constructor <;> linarith

theorem lt_nu_add_add_sum_mul {ι : Type*} (s : Finset ι) (a b : Ω) (z d : ι → Ω) (N : ℝ) (ha : (N : EReal) < addVal a)
    (hb : (N : EReal) < addVal b) (hz : ∀ l ∈ s, 0 ≤ addVal (z l)) (hd : ∀ l ∈ s, (N : EReal) < addVal (d l)) :
    (N : EReal) < addVal (a + b + ∑ l ∈ s, z l * d l) := by
  refine lt_nu_add (lt_nu_add ha hb) (lt_nu_sum _ _ _ (EReal.coe_ne_top N) fun l hl => ?_)
  rw [nu_mul]
  have := ereal_lt_add (hd l hl) (show ((0 : ℝ) : EReal) ≤ addVal (z l) by rw [EReal.coe_zero]; exact hz l hl)
  rw [add_zero, add_comm] at this
  exact this

theorem pos_and_lt_add_of_lt (Λ0 cT c0 N : ℝ) (hcT : cT ≤ 0) (hc0 : c0 ≤ 0) (hN : max Λ0 0 - cT - c0 + 1 < N)
    (nε : EReal) (hε : ((N + cT : ℝ) : EReal) < nε) :
    0 < nε ∧ (Λ0 : EReal) < nε + (c0 : EReal) := by
  have hc := pos_add_and_lt_of_const_lt Λ0 cT c0 N hcT hc0 hN
  refine ⟨lt_trans (EReal.coe_pos.mpr hc.1) hε, ?_⟩
  have := ereal_lt_add hε (le_refl (c0 : EReal))
  exact lt_trans (EReal.coe_lt_coe_iff.mpr hc.2) this

end Val

end

end Foliation.Curves.Local.NormalModule
