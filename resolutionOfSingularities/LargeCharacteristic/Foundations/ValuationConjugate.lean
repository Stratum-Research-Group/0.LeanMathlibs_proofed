import LargeCharacteristic.Foundations.ValuationExtension

noncomputable section

namespace LargeCharacteristic

variable {L E : Type*} [Field L] [Field E] [Algebra L E]

section ConjugateHelpers

private theorem realValuationConjugate_val (w : RealValuation E) {x : E} (hx : x ≠ 0) :
    ∃ r : ℝ, w x = r := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp ((w.ne_top_iff).mpr hx)
  exact ⟨r, hr.symm⟩

private theorem realValuationConjugate_exists_pow_mul [Algebra.IsAlgebraic L E]
    (w : RealValuation E) {x : E} (hx : x ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : L, c ≠ 0 ∧ w (x ^ n * algebraMap L E c) = 0 := by
  classical
  set q := minpoly L x with hqdef
  have hxi : IsIntegral L x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hq : q.Monic := minpoly.monic hxi
  set N := q.natDegree
  let f : ℕ → E := fun i => algebraMap L E (q.coeff i) * x ^ i
  have hsum : ∑ i ∈ Finset.range (N + 1), f i = 0 := by
    have h := minpoly.aeval L x
    rw [Polynomial.aeval_eq_sum_range] at h
    simpa [f, Algebra.smul_def] using h
  have hfN : f N ≠ 0 := by
    have : q.coeff N = 1 := hq.coeff_natDegree
    simp [f, this, hx]
  have hN : N ∈ Finset.range (N + 1) := Finset.self_mem_range_succ N
  obtain ⟨i0, hi0, hmin⟩ :=
    Finset.exists_min_image (Finset.range (N + 1)) (fun i => w (f i)) ⟨N, hN⟩
  have hfi0 : w (f i0) ≠ ⊤ := ne_top_of_le_ne_top ((w.ne_top_iff).mpr hfN) (hmin N hN)
  have hj : ∃ j ∈ Finset.range (N + 1), j ≠ i0 ∧ w (f j) = w (f i0) := by
    by_contra hcon
    push Not at hcon
    have hlt : ∀ j ∈ (Finset.range (N + 1)).erase i0, w (f i0) < w (f j) := fun j hj =>
      lt_of_le_of_ne (hmin j (Finset.mem_of_mem_erase hj))
        (Ne.symm (hcon j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)))
    have h1 := AddValuation.map_lt_sum w hfi0 hlt
    rw [← Finset.add_sum_erase _ _ hi0] at hsum
    rw [eq_neg_of_add_eq_zero_right hsum, AddValuation.map_neg] at h1
    exact lt_irrefl _ h1
  obtain ⟨j, -, hji, hjv⟩ := hj
  have key : ∀ a b : ℕ, a < b → f a ≠ 0 → f b ≠ 0 → w (f a) = w (f b) →
      ∃ n : ℕ, 0 < n ∧ ∃ c : L, c ≠ 0 ∧ w (x ^ n * algebraMap L E c) = 0 := by
    intro a b hab ha hb hv
    have hca : q.coeff a ≠ 0 := fun h => ha (by simp [f, h])
    have hcb : q.coeff b ≠ 0 := fun h => hb (by simp [f, h])
    refine ⟨b - a, Nat.sub_pos_of_lt hab, q.coeff b / q.coeff a, div_ne_zero hcb hca, ?_⟩
    set z := x ^ (b - a) * algebraMap L E (q.coeff b / q.coeff a)
    have hz : z * f a = f b := by
      have hca' : algebraMap L E (q.coeff a) ≠ 0 := (map_ne_zero_iff _ (algebraMap L E).injective).mpr hca
      simp only [z, f, map_div₀]
      rw [← pow_sub_mul_pow x hab.le]
      field_simp
    have hz0 : z ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hz; exact hb hz.symm
    obtain ⟨rz, hrz⟩ := realValuationConjugate_val w hz0
    obtain ⟨ra, hra⟩ := realValuationConjugate_val w ha
    have h2 := congrArg w hz
    rw [AddValuation.map_mul, ← hv, hrz, hra, ← WithTop.coe_add, WithTop.coe_inj] at h2
    rw [hrz]
    have : rz = 0 := by linarith
    rw [this]
    rfl
  have hfj : f j ≠ 0 := fun h => hfi0 (by rw [← hjv, h, AddValuation.map_zero])
  have hfi0' : f i0 ≠ 0 := fun h => hfi0 (by rw [h, AddValuation.map_zero])
  rcases lt_or_gt_of_ne hji with h | h
  · exact key j i0 h hfj hfi0' hjv
  · exact key i0 j h hfi0' hfj hjv.symm

private theorem realValuationConjugate_eq_zero_iff (w : RealValuation E) {z : E} (hz : z ≠ 0) :
    w z = 0 ↔ 0 ≤ w z ∧ 0 ≤ w z⁻¹ := by
  obtain ⟨r, hr⟩ := realValuationConjugate_val w hz
  obtain ⟨s, hs⟩ := realValuationConjugate_val w (inv_ne_zero hz)
  have h := AddValuation.map_mul w z z⁻¹
  rw [mul_inv_cancel₀ hz, AddValuation.map_one, hr, hs, ← WithTop.coe_add] at h
  have h' : r + s = 0 := by exact_mod_cast h.symm
  rw [hr, hs]
  constructor
  · intro h0
    have : r = 0 := by exact_mod_cast h0
    refine ⟨by rw [h0], ?_⟩
    have : s = 0 := by linarith
    rw [this]; rfl
  · rintro ⟨h1, h2⟩
    have h1' : 0 ≤ r := by exact_mod_cast h1
    have h2' : 0 ≤ s := by exact_mod_cast h2
    have : r = 0 := by linarith
    rw [this]; rfl

private theorem realValuationConjugate_eq_of_units [Algebra.IsAlgebraic L E]
    (v₁ v₂ : RealValuation E) (h : ∀ x : L, v₁ (algebraMap L E x) = v₂ (algebraMap L E x))
    (hu : ∀ z : E, v₁ z = 0 → v₂ z = 0) : v₁ = v₂ := by
  refine AddValuation.ext fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨n, hn, c, hc, hz⟩ := realValuationConjugate_exists_pow_mul (L := L) v₁ hx
  have hz2 := hu _ hz
  have hc0 : algebraMap L E c ≠ 0 := (map_ne_zero_iff _ (algebraMap L E).injective).mpr hc
  obtain ⟨r₁, hr₁⟩ := realValuationConjugate_val v₁ hx
  obtain ⟨r₂, hr₂⟩ := realValuationConjugate_val v₂ hx
  obtain ⟨s, hs⟩ := realValuationConjugate_val v₁ hc0
  have hs2 : v₂ (algebraMap L E c) = s := by rw [← h, hs]
  rw [AddValuation.map_mul, AddValuation.map_pow, hr₁, hs, ← WithTop.coe_nsmul,
    ← WithTop.coe_add] at hz
  rw [AddValuation.map_mul, AddValuation.map_pow, hr₂, hs2, ← WithTop.coe_nsmul,
    ← WithTop.coe_add] at hz2
  have e1 : n • r₁ + s = 0 := by exact_mod_cast hz
  have e2 : n • r₂ + s = 0 := by exact_mod_cast hz2
  rw [nsmul_eq_mul] at e1 e2
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have : r₁ = r₂ := mul_left_cancel₀ hn' (by linarith)
  rw [hr₁, hr₂, this]

end ConjugateHelpers

section ConjugateHelpers2

private def realValuationConjugate_rv (u : RealValuation E) (y : E) : ℝ := (u y).untopD 0

private theorem realValuationConjugate_rv_spec (u : RealValuation E) {y : E} (hy : y ≠ 0) :
    u y = (realValuationConjugate_rv u y : WithTop ℝ) := by
  obtain ⟨r, hr⟩ := realValuationConjugate_val u hy
  rw [realValuationConjugate_rv, hr, WithTop.untopD_coe]

private theorem realValuationConjugate_rv_mul (u : RealValuation E) {x y : E} (hx : x ≠ 0)
    (hy : y ≠ 0) :
    realValuationConjugate_rv u (x * y) = realValuationConjugate_rv u x + realValuationConjugate_rv u y := by
  have h := AddValuation.map_mul u x y
  rw [realValuationConjugate_rv_spec u (mul_ne_zero hx hy), realValuationConjugate_rv_spec u hx,
    realValuationConjugate_rv_spec u hy, ← WithTop.coe_add, WithTop.coe_inj] at h
  exact h

private theorem realValuationConjugate_rv_pow (u : RealValuation E) {x : E} (hx : x ≠ 0) (m : ℕ) :
    realValuationConjugate_rv u (x ^ m) = m * realValuationConjugate_rv u x := by
  have h := AddValuation.map_pow u x m
  rw [realValuationConjugate_rv_spec u (pow_ne_zero m hx), realValuationConjugate_rv_spec u hx,
    ← WithTop.coe_nsmul, WithTop.coe_inj, nsmul_eq_mul] at h
  exact h

private theorem realValuationConjugate_rv_one (u : RealValuation E) :
    realValuationConjugate_rv u 1 = 0 := by
  rw [realValuationConjugate_rv, AddValuation.map_one]
  exact WithTop.untopD_coe 0 0

private theorem realValuationConjugate_rv_inv (u : RealValuation E) {x : E} (hx : x ≠ 0) :
    realValuationConjugate_rv u x⁻¹ = - realValuationConjugate_rv u x := by
  have h := realValuationConjugate_rv_mul u hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, realValuationConjugate_rv_one] at h
  linarith

private theorem realValuationConjugate_rv_neg_iff (u : RealValuation E) {x : E} (hx : x ≠ 0) :
    u x < 0 ↔ realValuationConjugate_rv u x < 0 := by
  rw [realValuationConjugate_rv_spec u hx]
  exact_mod_cast Iff.rfl

private theorem realValuationConjugate_rv_pos_iff (u : RealValuation E) {x : E} (hx : x ≠ 0) :
    0 < u x ↔ 0 < realValuationConjugate_rv u x := by
  rw [realValuationConjugate_rv_spec u hx]
  exact_mod_cast Iff.rfl

private theorem realValuationConjugate_rv_nonneg_iff (u : RealValuation E) {x : E} (hx : x ≠ 0) :
    0 ≤ u x ↔ 0 ≤ realValuationConjugate_rv u x := by
  rw [realValuationConjugate_rv_spec u hx]
  exact_mod_cast Iff.rfl

private theorem realValuationConjugate_ne_zero_of_neg (u : RealValuation E) {x : E}
    (hx : u x < 0) : x ≠ 0 := by
  rintro rfl
  rw [AddValuation.map_zero] at hx
  exact not_top_lt hx

private theorem realValuationConjugate_eq_of_le [Algebra.IsAlgebraic L E] (v₁ v₂ : RealValuation E)
    (h : ∀ x : L, v₁ (algebraMap L E x) = v₂ (algebraMap L E x))
    (hle : ∀ x : E, 0 ≤ v₁ x → 0 ≤ v₂ x) : v₁ = v₂ := by
  refine realValuationConjugate_eq_of_units v₁ v₂ h fun z hz => ?_
  have hz0 : z ≠ 0 := by
    rintro rfl; rw [AddValuation.map_zero] at hz; exact WithTop.top_ne_zero hz
  rw [realValuationConjugate_eq_zero_iff v₁ hz0] at hz
  rw [realValuationConjugate_eq_zero_iff v₂ hz0]
  exact ⟨hle _ hz.1, hle _ hz.2⟩

private theorem realValuationConjugate_exists_sep [Algebra.IsAlgebraic L E] (w w' : RealValuation E)
    (h : ∀ x : L, w (algebraMap L E x) = w' (algebraMap L E x)) (hne : w ≠ w') :
    ∃ a : E, w a < 0 ∧ 0 < w' a := by
  have h1 : ¬ ∀ x : E, 0 ≤ w' x → 0 ≤ w x := fun H =>
    hne (realValuationConjugate_eq_of_le (L := L) w' w (fun x => (h x).symm) H).symm
  have h2 : ¬ ∀ x : E, 0 ≤ w x → 0 ≤ w' x := fun H =>
    hne (realValuationConjugate_eq_of_le (L := L) w w' h H)
  push Not at h1 h2
  obtain ⟨x, hx1, hx2⟩ := h1
  obtain ⟨y, hy1, hy2⟩ := h2
  have hx0 : x ≠ 0 := realValuationConjugate_ne_zero_of_neg w hx2
  have hy0 : y ≠ 0 := realValuationConjugate_ne_zero_of_neg w' hy2
  have ha0 : x * y⁻¹ ≠ 0 := mul_ne_zero hx0 (inv_ne_zero hy0)
  refine ⟨x * y⁻¹, ?_, ?_⟩
  · rw [realValuationConjugate_rv_neg_iff w ha0, realValuationConjugate_rv_mul w hx0 (inv_ne_zero hy0),
      realValuationConjugate_rv_inv w hy0]
    rw [realValuationConjugate_rv_neg_iff w hx0] at hx2
    rw [realValuationConjugate_rv_nonneg_iff w hy0] at hy1
    linarith
  · rw [realValuationConjugate_rv_pos_iff w' ha0, realValuationConjugate_rv_mul w' hx0 (inv_ne_zero hy0),
      realValuationConjugate_rv_inv w' hy0]
    rw [realValuationConjugate_rv_nonneg_iff w' hx0] at hx1
    rw [realValuationConjugate_rv_neg_iff w' hy0] at hy2
    linarith

end ConjugateHelpers2

section ConjugateHelpers3

private theorem realValuationConjugate_exists_nat {ι : Type*} (s : Finset ι) (P : ι → ℕ → Prop)
    (hmono : ∀ i ∈ s, ∀ m m', m ≤ m' → P i m → P i m') (h : ∀ i ∈ s, ∃ m, P i m) :
    ∃ m, 1 ≤ m ∧ ∀ i ∈ s, P i m := by
  classical
  choose! M hM using h
  refine ⟨s.sup M + 1, by omega, fun i hi => hmono i hi _ _ ?_ (hM i hi)⟩
  exact (Finset.le_sup hi).trans (Nat.le_succ _)

private theorem realValuationConjugate_approx_step (v w' : RealValuation E) {ι : Type*}
    (s : Finset ι) (w : ι → RealValuation E) {z b : E} (hvz : v z < 0)
    (hwz : ∀ i ∈ s, 0 < w i z) (hvb : v b < 0) (hw'b : 0 < w' b) :
    ∃ x : E, v x < 0 ∧ 0 < w' x ∧ ∀ i ∈ s, 0 < w i x := by
  have hz0 : z ≠ 0 := realValuationConjugate_ne_zero_of_neg v hvz
  have hb0 : b ≠ 0 := realValuationConjugate_ne_zero_of_neg v hvb
  obtain ⟨m, hm1, hm⟩ := realValuationConjugate_exists_nat s
    (fun i m => 0 < (m : ℝ) * realValuationConjugate_rv (w i) z + realValuationConjugate_rv (w i) b)
    (fun i hi m m' hmm' hP => by
      have hr : 0 < realValuationConjugate_rv (w i) z := (realValuationConjugate_rv_pos_iff (w i) hz0).mp (hwz i hi)
      have : (m : ℝ) ≤ m' := by exact_mod_cast hmm'
      nlinarith)
    (fun i hi => by
      have hr : 0 < realValuationConjugate_rv (w i) z := (realValuationConjugate_rv_pos_iff (w i) hz0).mp (hwz i hi)
      obtain ⟨m, hm⟩ := exists_nat_gt (-(realValuationConjugate_rv (w i) b) / realValuationConjugate_rv (w i) z)
      refine ⟨m, ?_⟩
      rw [div_lt_iff₀ hr] at hm
      linarith)
  have hrvz : realValuationConjugate_rv v z < 0 := (realValuationConjugate_rv_neg_iff v hz0).mp hvz
  have hrvb : realValuationConjugate_rv v b < 0 := (realValuationConjugate_rv_neg_iff v hb0).mp hvb
  have hrw'b : 0 < realValuationConjugate_rv w' b := (realValuationConjugate_rv_pos_iff w' hb0).mp hw'b
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  by_cases hw'z : 0 ≤ w' z
  · have hx0 : z ^ m * b ≠ 0 := mul_ne_zero (pow_ne_zero m hz0) hb0
    have key : ∀ u : RealValuation E, realValuationConjugate_rv u (z ^ m * b) = m * realValuationConjugate_rv u z + realValuationConjugate_rv u b := fun u => by
      rw [realValuationConjugate_rv_mul u (pow_ne_zero m hz0) hb0, realValuationConjugate_rv_pow u hz0]
    refine ⟨z ^ m * b, ?_, ?_, fun i hi => ?_⟩
    · rw [realValuationConjugate_rv_neg_iff v hx0, key]
      nlinarith
    · rw [realValuationConjugate_rv_pos_iff w' hx0, key]
      have : 0 ≤ realValuationConjugate_rv w' z := (realValuationConjugate_rv_nonneg_iff w' hz0).mp hw'z
      nlinarith
    · rw [realValuationConjugate_rv_pos_iff (w i) hx0, key]
      exact hm i hi
  · push Not at hw'z
    set y := z ^ m with hy
    have hy0 : y ≠ 0 := pow_ne_zero m hz0
    have hneg : ∀ u : RealValuation E, u z < 0 → u (1 + y) = u y := fun u hu => by
      refine AddValuation.map_add_eq_of_lt_right u ?_
      rw [AddValuation.map_one, realValuationConjugate_rv_neg_iff u hy0,
        realValuationConjugate_rv_pow u hz0]
      have := (realValuationConjugate_rv_neg_iff u hz0).mp hu
      have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      nlinarith
    have hpos : ∀ u : RealValuation E, 0 < u z → u (1 + y) = 0 := fun u hu => by
      rw [AddValuation.map_add_eq_of_lt_left u, AddValuation.map_one]
      rw [AddValuation.map_one, realValuationConjugate_rv_pos_iff u hy0,
        realValuationConjugate_rv_pow u hz0]
      have := (realValuationConjugate_rv_pos_iff u hz0).mp hu
      have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      nlinarith
    have h1y : 1 + y ≠ 0 := by
      intro h0
      have := hneg w' hw'z
      rw [h0, AddValuation.map_zero] at this
      exact (w'.ne_top_iff.mpr hy0) this.symm
    have hx0 : b * y * (1 + y)⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero hb0 hy0) (inv_ne_zero h1y)
    have key : ∀ u : RealValuation E,
        realValuationConjugate_rv u (b * y * (1 + y)⁻¹) = realValuationConjugate_rv u b + realValuationConjugate_rv u y - realValuationConjugate_rv u (1 + y) := fun u => by
      rw [realValuationConjugate_rv_mul u (mul_ne_zero hb0 hy0) (inv_ne_zero h1y),
        realValuationConjugate_rv_mul u hb0 hy0, realValuationConjugate_rv_inv u h1y]
      ring
    have hrv_eq : ∀ u : RealValuation E, u (1 + y) = u y → realValuationConjugate_rv u (1 + y) = realValuationConjugate_rv u y := fun u hu => by
      simp only [realValuationConjugate_rv, hu]
    have hrv_zero : ∀ u : RealValuation E, u (1 + y) = 0 → realValuationConjugate_rv u (1 + y) = 0 := fun u hu => by
      simp only [realValuationConjugate_rv, hu]
      exact WithTop.untopD_coe 0 0
    refine ⟨b * y * (1 + y)⁻¹, ?_, ?_, fun i hi => ?_⟩
    · rw [realValuationConjugate_rv_neg_iff v hx0, key, hrv_eq v (hneg v hvz)]
      linarith
    · rw [realValuationConjugate_rv_pos_iff w' hx0, key, hrv_eq w' (hneg w' hw'z)]
      linarith
    · rw [realValuationConjugate_rv_pos_iff (w i) hx0, key, hrv_zero (w i) (hpos (w i) (hwz i hi)),
        hy, realValuationConjugate_rv_pow (w i) hz0]
      have := hm i hi
      linarith

private theorem realValuationConjugate_approx (v : RealValuation E) {ι : Type*} (w : ι → RealValuation E)
    (a : ι → E) {s : Finset ι} (hs : s.Nonempty) (ha : ∀ i ∈ s, v (a i) < 0 ∧ 0 < w i (a i)) :
    ∃ z : E, v z < 0 ∧ ∀ i ∈ s, 0 < w i z := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j =>
    refine ⟨a j, (ha j (Finset.mem_singleton_self j)).1, fun i hi => ?_⟩
    rw [Finset.mem_singleton.mp hi]
    exact (ha j (Finset.mem_singleton_self j)).2
  | cons j s hj hs ih =>
    obtain ⟨z, hvz, hwz⟩ := ih fun i hi => ha i (Finset.mem_cons_of_mem hi)
    obtain ⟨x, hvx, hw'x, hwx⟩ := realValuationConjugate_approx_step v (w j) s w hvz hwz
      (ha j (Finset.mem_cons_self j s)).1 (ha j (Finset.mem_cons_self j s)).2
    refine ⟨x, hvx, fun i hi => ?_⟩
    rcases Finset.mem_cons.mp hi with rfl | hi'
    · exact hw'x
    · exact hwx i hi'

end ConjugateHelpers3

section ConjugateHelpers4

open Polynomial

private theorem realValuationConjugate_nonneg_of_conj [FiniteDimensional L E] [Normal L E]
    (v₁ v₂ : RealValuation E) (h : ∀ x : L, v₁ (algebraMap L E x) = v₂ (algebraMap L E x))
    {z : E} (hz : ∀ τ : E ≃ₐ[L] E, 0 ≤ v₁ (τ z)) : 0 ≤ v₂ z := by
  classical
  have hzi : IsIntegral L z := Algebra.IsIntegral.isIntegral z
  set g := minpoly L z with hgdef
  have hg : g.Monic := minpoly.monic hzi
  have hspl : (g.map (algebraMap L E)).Splits := Normal.splits inferInstance z
  have hprod := hspl.eq_prod_roots_of_monic (hg.map _)
  have hroots : ∀ θ ∈ (g.map (algebraMap L E)).roots, 0 ≤ v₁ θ := by
    intro θ hθ
    rw [Polynomial.mem_roots_map (minpoly.ne_zero hzi)] at hθ
    have hmin : g = minpoly L θ := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hzi)
      (by rwa [Polynomial.aeval_def]) hg
    obtain ⟨τ, hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit E).mp hmin.symm
    rw [← hτ]
    exact hz τ
  let O : Subring E :=
    { carrier := {x | 0 ≤ v₁ x}
      mul_mem' := fun {a b} ha hb => by
        show 0 ≤ v₁ (a * b)
        rw [AddValuation.map_mul]; exact add_nonneg ha hb
      one_mem' := by show 0 ≤ v₁ 1; rw [AddValuation.map_one]
      add_mem' := fun {a b} ha hb => AddValuation.map_le_add v₁ ha hb
      zero_mem' := by show 0 ≤ v₁ 0; rw [AddValuation.map_zero]; exact le_top
      neg_mem' := fun {a} ha => by show 0 ≤ v₁ (-a); rw [AddValuation.map_neg]; exact ha }
  have hlift : g.map (algebraMap L E) ∈ Polynomial.lifts O.subtype := by
    rw [hprod]
    refine Subsemiring.multiset_prod_mem _ _ fun q hq => ?_
    obtain ⟨θ, hθ, rfl⟩ := Multiset.mem_map.mp hq
    exact ⟨X - C ⟨θ, hroots θ hθ⟩, by simp⟩
  have hcoeff : ∀ i, 0 ≤ v₂ (algebraMap L E (g.coeff i)) := by
    intro i
    obtain ⟨c, hc⟩ := (Polynomial.lifts_iff_coeff_lifts _).mp hlift i
    rw [← h, ← Polynomial.coeff_map, ← hc]
    exact c.2
  by_contra hneg
  push Not at hneg
  have hz0 : z ≠ 0 := realValuationConjugate_ne_zero_of_neg v₂ hneg
  have hrz : realValuationConjugate_rv v₂ z < 0 :=
    (realValuationConjugate_rv_neg_iff v₂ hz0).mp hneg
  set N := g.natDegree
  have hN : 0 < N := minpoly.natDegree_pos hzi
  let f : ℕ → E := fun i => algebraMap L E (g.coeff i) * z ^ i
  have hsum : ∑ i ∈ Finset.range (N + 1), f i = 0 := by
    have h0 := minpoly.aeval L z
    rw [Polynomial.aeval_eq_sum_range] at h0
    simpa [f, Algebra.smul_def] using h0
  have hfN : f N = z ^ N := by
    have : g.coeff N = 1 := hg.coeff_natDegree
    simp [f, this]
  rw [Finset.sum_range_succ, hfN] at hsum
  have hzN : z ^ N ≠ 0 := pow_ne_zero N hz0
  have hlt : ∀ i ∈ Finset.range N, v₂ (z ^ N) < v₂ (f i) := by
    intro i hi
    have hiN : i < N := Finset.mem_range.mp hi
    by_cases hc : g.coeff i = 0
    · have : f i = 0 := by simp [f, hc]
      rw [this, AddValuation.map_zero]
      exact lt_top_iff_ne_top.mpr ((v₂.ne_top_iff).mpr hzN)
    · have hc' : algebraMap L E (g.coeff i) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap L E).injective).mpr hc
      have hfi : f i ≠ 0 := mul_ne_zero hc' (pow_ne_zero i hz0)
      rw [realValuationConjugate_rv_spec v₂ hzN, realValuationConjugate_rv_spec v₂ hfi,
        WithTop.coe_lt_coe, realValuationConjugate_rv_pow v₂ hz0,
        realValuationConjugate_rv_mul v₂ hc' (pow_ne_zero i hz0), realValuationConjugate_rv_pow v₂ hz0]
      have h1 := (realValuationConjugate_rv_nonneg_iff v₂ hc').mp (hcoeff i)
      have h2 : (i : ℝ) < N := by exact_mod_cast hiN
      nlinarith
  have h3 := AddValuation.map_lt_sum v₂ ((v₂.ne_top_iff).mpr hzN) hlt
  rw [eq_neg_of_add_eq_zero_left hsum, AddValuation.map_neg] at h3
  exact lt_irrefl _ h3

end ConjugateHelpers4

theorem RealValuation.eq_of_nonneg_iff [Algebra.IsAlgebraic L E] (v₁ v₂ : RealValuation E)
    (h : ∀ x : L, v₁ (algebraMap L E x) = v₂ (algebraMap L E x))
    (hO : ∀ x : E, 0 ≤ v₁ x ↔ 0 ≤ v₂ x) : v₁ = v₂ := by
  refine realValuationConjugate_eq_of_units v₁ v₂ h fun z hz => ?_
  have hz0 : z ≠ 0 := by
    rintro rfl; rw [AddValuation.map_zero] at hz; exact WithTop.top_ne_zero hz
  rw [realValuationConjugate_eq_zero_iff v₁ hz0] at hz
  rw [realValuationConjugate_eq_zero_iff v₂ hz0, ← hO, ← hO]
  exact hz

theorem RealValuation.exists_algEquiv_of_finiteDimensional [FiniteDimensional L E] [Normal L E]
    (v₁ v₂ : RealValuation E) (h : ∀ x : L, v₁ (algebraMap L E x) = v₂ (algebraMap L E x)) :
    ∃ σ : E ≃ₐ[L] E, ∀ x : E, v₂ x = v₁ (σ x) := by
  classical
  by_contra hne
  push Not at hne
  let w : (E ≃ₐ[L] E) → RealValuation E := fun σ => v₁.comap (σ : E →+* E)
  have hw : ∀ σ x, w σ x = v₁ (σ x) := fun _ _ => rfl
  have hwL : ∀ σ (x : L), v₂ (algebraMap L E x) = w σ (algebraMap L E x) := by
    intro σ x
    rw [hw, AlgEquiv.commutes, h]
  have hsep : ∀ σ, ∃ a : E, v₂ a < 0 ∧ 0 < w σ a := by
    intro σ
    refine realValuationConjugate_exists_sep (L := L) v₂ (w σ) (hwL σ) fun heq => ?_
    obtain ⟨x, hx⟩ := hne σ
    exact hx (by rw [heq, hw])
  choose a ha using hsep
  obtain ⟨z, hvz, hwz⟩ := realValuationConjugate_approx v₂ w a Finset.univ_nonempty
    (fun σ _ => ha σ)
  have := realValuationConjugate_nonneg_of_conj v₁ v₂ h (z := z)
    (fun τ => (hwz τ (Finset.mem_univ τ)).le)
  exact absurd hvz (not_lt.mpr this)

end LargeCharacteristic

end
