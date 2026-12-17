import Mathlib
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.IteratedTaylorSeriesBounds
universe u

open scoped NNReal
open Filter

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.TotalDegreeCoeffBound

variable {K : Type u} [Field K]

structure IsTotalDegreeCoeffBound (p : ℕ) (F : K → ℕ → ℝ≥0) : Prop where
  zero : ∀ n, F 0 n = 0
  one : ∀ n, F 1 n ≤ if n = 0 then 1 else 0
  neg : ∀ x n, F (-x) n ≤ F x n
  add : ∀ x y n, F (x + y) n ≤ max (F x n) (F y n)
  mul : ∀ x y n, F (x * y) n ≤ (Finset.HasAntidiagonal.antidiagonal n).sup (fun q => F x q.1 * F y q.2)
  frob : ∀ x n, F (x ^ p) n ≤ if p ∣ n then F x (n / p) ^ p else 0

def weighted (F : K → ℕ → ℝ≥0) (ρ : ℝ≥0) : K → ℕ → ℝ≥0 := fun x n => F x n * ρ ^ n

def IsBoundedWithTailUpTo (F : K → ℕ → ℝ≥0) (N : ℕ) (C ε : ℝ≥0) (M : ℕ) (x : K) : Prop :=
  ∀ n ≤ N, F x n ≤ C ∧ (M < n → F x n ≤ C * ε)

def IsOneBoundedWithTailUpTo (F : K → ℕ → ℝ≥0) (N : ℕ) (σ ε : ℝ≥0) (M : ℕ) (x : K) : Prop :=
  ∀ n ≤ N, F x n ≤ 1 ∧ (1 ≤ n → F x n ≤ σ) ∧ (M < n → F x n ≤ ε)

theorem IsTotalDegreeCoeffBound.weighted {p : ℕ} {F : K → ℕ → ℝ≥0} (h : IsTotalDegreeCoeffBound p F) (ρ : ℝ≥0) : IsTotalDegreeCoeffBound p (Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.TotalDegreeCoeffBound.weighted F ρ) := by
  refine ⟨fun n => ?_, fun n => ?_, fun x n => ?_, fun x y n => ?_, fun x y n => ?_, fun x n => ?_⟩
  · simp [Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.TotalDegreeCoeffBound.weighted, h.zero]
  · unfold Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.TotalDegreeCoeffBound.weighted
    have := h.one n
    split_ifs at this ⊢ with hn
    · subst hn; simpa using this
    · have : F 1 n = 0 := le_antisymm this zero_le'
      simp [this]
  · exact mul_le_mul' (h.neg x n) le_rfl
  · unfold Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.TotalDegreeCoeffBound.weighted
    calc F (x + y) n * ρ ^ n ≤ max (F x n) (F y n) * ρ ^ n := mul_le_mul' (h.add x y n) le_rfl
      _ = max (F x n * ρ ^ n) (F y n * ρ ^ n) := max_mul_of_nonneg _ _ zero_le'
  · unfold Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.TotalDegreeCoeffBound.weighted
    obtain ⟨q, hq, hqe⟩ := Finset.exists_mem_eq_sup (Finset.HasAntidiagonal.antidiagonal n)
      ⟨(0, n), by simp⟩ (fun q => F x q.1 * F y q.2)
    have hqn : q.1 + q.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
    calc F (x * y) n * ρ ^ n ≤ (F x q.1 * F y q.2) * ρ ^ n := by
          rw [← hqe]; exact mul_le_mul' (h.mul x y n) le_rfl
      _ = (F x q.1 * ρ ^ q.1) * (F y q.2 * ρ ^ q.2) := by rw [← hqn, pow_add]; ring
      _ ≤ _ := Finset.le_sup (f := fun q => F x q.1 * ρ ^ q.1 * (F y q.2 * ρ ^ q.2)) hq
  · unfold Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.TotalDegreeCoeffBound.weighted
    have := h.frob x n
    split_ifs at this ⊢ with hd
    · rcases Nat.eq_zero_or_pos p with hp | hp
      · subst hp
        obtain ⟨k, rfl⟩ := hd
        simp only [zero_mul, pow_zero, mul_one] at this ⊢
        exact this
      · obtain ⟨k, rfl⟩ := hd
        rw [Nat.mul_div_cancel_left k hp] at this ⊢
        calc F (x ^ p) (p * k) * ρ ^ (p * k) ≤ F x k ^ p * ρ ^ (p * k) := mul_le_mul' this le_rfl
          _ = (F x k * ρ ^ k) ^ p := by rw [mul_pow, ← pow_mul, mul_comm k p]
    · have : F (x ^ p) n = 0 := le_antisymm this zero_le'
      simp [this]

section
variable {R : Type*} [CommRing R] (p : ℕ) [hp : Fact p.Prime] [CharP R p]

private theorem coeff_pow_eq_ite_dvd (f : PowerSeries R) (k : ℕ) :
    PowerSeries.coeff k (f ^ p) = if p ∣ k then PowerSeries.coeff (k / p) f ^ p else 0 := by
  have : ExpChar R p := ExpChar.prime hp.out
  have h := PowerSeries.coeff_coe_trunc_of_lt (R := R) (f := f ^ p) (Nat.lt_succ_self k)
  rw [← h, ← PowerSeries.trunc_trunc_pow, PowerSeries.coeff_coe_trunc_of_lt (Nat.lt_succ_self k),
    ← Polynomial.coe_pow, Polynomial.coeff_coe]
  rw [← Polynomial.map_frobenius_expand, Polynomial.coeff_map, Polynomial.coeff_expand hp.out.pos]
  split_ifs with hd
  · rw [frobenius_def, PowerSeries.coeff_trunc, if_pos]
    calc k / p ≤ k := Nat.div_le_self _ _
      _ < k + 1 := Nat.lt_succ_self k
  · simp

end

noncomputable def totalDegreeCoeffSup (v : Valuation K ℝ≥0) (f : PowerSeries (PowerSeries K)) (n : ℕ) : ℝ≥0 :=
  (Finset.HasAntidiagonal.antidiagonal n).sup
    (fun q => v (PowerSeries.coeff q.1 (PowerSeries.coeff q.2 f)))

private theorem coeff_coeff_le_totalDegreeCoeffSup_of_mem_antidiagonal (v : Valuation K ℝ≥0) (f : PowerSeries (PowerSeries K)) {n : ℕ} {q : ℕ × ℕ}
    (hq : q ∈ Finset.HasAntidiagonal.antidiagonal n) :
    v (PowerSeries.coeff q.1 (PowerSeries.coeff q.2 f)) ≤ totalDegreeCoeffSup v f n :=
  Finset.le_sup (f := fun q => v (PowerSeries.coeff q.1 (PowerSeries.coeff q.2 f))) hq

theorem coeff_coeff_le_totalDegreeCoeffSup (v : Valuation K ℝ≥0) (f : PowerSeries (PowerSeries K)) (m l : ℕ) :
    v (PowerSeries.coeff m (PowerSeries.coeff l f)) ≤ totalDegreeCoeffSup v f (m + l) :=
  coeff_coeff_le_totalDegreeCoeffSup_of_mem_antidiagonal v f (q := (m, l)) (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl)

theorem totalDegreeCoeffSup_zero (v : Valuation K ℝ≥0) (f : PowerSeries (PowerSeries K)) :
    totalDegreeCoeffSup v f 0 = v (PowerSeries.coeff 0 (PowerSeries.coeff 0 f)) := by
  simp [totalDegreeCoeffSup]

set_option maxHeartbeats 600000 in
theorem isTotalDegreeCoeffBound_totalDegreeCoeffSup (p : ℕ) [Fact p.Prime] [CharP K p] (v : Valuation K ℝ≥0)
    (Φ : K →+* PowerSeries (PowerSeries K)) : IsTotalDegreeCoeffBound p (fun x n => totalDegreeCoeffSup v (Φ x) n) := by
  have : CharP (PowerSeries K) p :=
    charP_of_injective_algebraMap (R := K) (A := PowerSeries K) (fun a b h => by
      rw [PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply] at h
      simpa using PowerSeries.C_injective h) p
  refine ⟨fun n => ?_, fun n => ?_, fun x n => ?_, fun x y n => ?_, fun x y n => ?_, fun x n => ?_⟩
  · simp [totalDegreeCoeffSup]
  · refine Finset.sup_le fun q hq => ?_
    rw [map_one, PowerSeries.coeff_one]
    have hqn := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
    split_ifs with h2 hn hn
    · rw [PowerSeries.coeff_one]; split_ifs <;> simp
    · rw [PowerSeries.coeff_one, if_neg (by omega)]; simp
    · simp
    · simp
  · refine Finset.sup_le fun q hq => ?_
    rw [map_neg, map_neg, map_neg, Valuation.map_neg]
    exact coeff_coeff_le_totalDegreeCoeffSup_of_mem_antidiagonal v _ hq
  · refine Finset.sup_le fun q hq => ?_
    rw [map_add, map_add, map_add]
    exact (Valuation.map_add v _ _).trans (max_le_max (coeff_coeff_le_totalDegreeCoeffSup_of_mem_antidiagonal v _ hq) (coeff_coeff_le_totalDegreeCoeffSup_of_mem_antidiagonal v _ hq))
  · refine Finset.sup_le fun q hq => ?_
    have hqn := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
    rw [map_mul, PowerSeries.coeff_mul, map_sum]
    refine v.map_sum_le fun r hr => ?_
    rw [PowerSeries.coeff_mul]
    refine v.map_sum_le fun t ht => ?_
    have hrn := Finset.HasAntidiagonal.mem_antidiagonal.1 hr
    have htn := Finset.HasAntidiagonal.mem_antidiagonal.1 ht
    rw [map_mul]
    have hmem : (t.1 + r.1, t.2 + r.2) ∈ Finset.HasAntidiagonal.antidiagonal n :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp only; omega)
    calc v (PowerSeries.coeff t.1 (PowerSeries.coeff r.1 (Φ x))) * v (PowerSeries.coeff t.2 (PowerSeries.coeff r.2 (Φ y)))
        ≤ totalDegreeCoeffSup v (Φ x) (t.1 + r.1) * totalDegreeCoeffSup v (Φ y) (t.2 + r.2) := mul_le_mul' (coeff_coeff_le_totalDegreeCoeffSup v _ _ _) (coeff_coeff_le_totalDegreeCoeffSup v _ _ _)
      _ ≤ _ := Finset.le_sup (s := Finset.HasAntidiagonal.antidiagonal n)
          (f := fun q => totalDegreeCoeffSup v (Φ x) q.1 * totalDegreeCoeffSup v (Φ y) q.2) hmem
  · rw [map_pow]
    split_ifs with hd
    · refine Finset.sup_le fun q hq => ?_
      have hqn := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      rw [coeff_pow_eq_ite_dvd p]
      split_ifs with h2
      · rw [coeff_pow_eq_ite_dvd p]
        split_ifs with h1
        · rw [map_pow]
          refine pow_le_pow_left₀ zero_le' ?_ p
          obtain ⟨a, ha⟩ := h1
          obtain ⟨b, hb⟩ := h2
          have hp0 : 0 < p := (Fact.out : p.Prime).pos
          have e1 : q.1 / p = a := by rw [ha]; exact Nat.mul_div_cancel_left a hp0
          have e2 : q.2 / p = b := by rw [hb]; exact Nat.mul_div_cancel_left b hp0
          have e3 : n / p = a + b := by
            rw [← hqn, ha, hb, ← mul_add]; exact Nat.mul_div_cancel_left _ hp0
          rw [e1, e2, e3]
          exact coeff_coeff_le_totalDegreeCoeffSup v _ _ _
        · simp
      · simp
    · refine Finset.sup_le fun q hq => ?_
      have hqn := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      rw [coeff_pow_eq_ite_dvd p]
      split_ifs with h2
      · rw [coeff_pow_eq_ite_dvd p]
        split_ifs with h1
        · exact absurd (hqn ▸ dvd_add h1 h2) hd
        · simp
      · simp

theorem isBoundedWithTailUpTo_of_mem_subringClosure (κ' G : Set K) :
    ∀ x ∈ Subring.closure (κ' ∪ G), ∃ d : ℕ, ∀ {p : ℕ} (F : K → ℕ → ℝ≥0), IsTotalDegreeCoeffBound p F →
      ∀ (N : ℕ) (ε B : ℝ≥0) (M : ℕ), ε ≤ 1 → 1 ≤ B →
      (∀ c ∈ κ', IsBoundedWithTailUpTo F N 1 ε M c) → (∀ g ∈ G, IsBoundedWithTailUpTo F N B ε M g) → IsBoundedWithTailUpTo F N (B ^ d) ε (d * M) x := by
  intro x hx
  induction hx using Subring.closure_induction with
  | mem x hx =>
    refine ⟨1, fun F hF N ε B M hε hB hκ hG => ?_⟩
    rw [pow_one, one_mul]
    rcases hx with hx | hx
    · intro n hn
      obtain ⟨h1, h2⟩ := hκ x hx n hn
      exact ⟨h1.trans hB, fun h => (h2 h).trans (by rw [one_mul]; exact le_mul_of_one_le_left zero_le hB)⟩
    · exact hG x hx
  | zero =>
    refine ⟨0, fun F hF N ε B M _ _ _ _ n _ => ?_⟩
    rw [hF.zero]; exact ⟨zero_le, fun _ => zero_le⟩
  | one =>
    refine ⟨0, fun F hF N ε B M _ _ _ _ n _ => ?_⟩
    have h := hF.one n
    refine ⟨?_, fun hn => ?_⟩
    · refine h.trans ?_
      rw [pow_zero]; split_ifs <;> simp
    · rw [zero_mul] at hn
      rw [if_neg (by omega)] at h
      exact h.trans zero_le
  | add x y _ _ ihx ihy =>
    obtain ⟨dx, hdx⟩ := ihx
    obtain ⟨dy, hdy⟩ := ihy
    refine ⟨max dx dy, fun F hF N ε B M hε hB hκ hG n hn => ?_⟩
    have ex := hdx F hF N ε B M hε hB hκ hG n hn
    have ey := hdy F hF N ε B M hε hB hκ hG n hn
    have bx : B ^ dx ≤ B ^ max dx dy := pow_le_pow_right₀ hB (le_max_left _ _)
    have by' : B ^ dy ≤ B ^ max dx dy := pow_le_pow_right₀ hB (le_max_right _ _)
    refine ⟨(hF.add x y n).trans (max_le (ex.1.trans bx) (ey.1.trans by')), fun hMn => ?_⟩
    have hx' : dx * M < n := lt_of_le_of_lt (Nat.mul_le_mul_right M (le_max_left dx dy)) hMn
    have hy' : dy * M < n := lt_of_le_of_lt (Nat.mul_le_mul_right M (le_max_right dx dy)) hMn
    exact (hF.add x y n).trans (max_le ((ex.2 hx').trans (mul_le_mul' bx le_rfl))
      ((ey.2 hy').trans (mul_le_mul' by' le_rfl)))
  | neg x _ ihx =>
    obtain ⟨dx, hdx⟩ := ihx
    refine ⟨dx, fun F hF N ε B M hε hB hκ hG n hn => ?_⟩
    have ex := hdx F hF N ε B M hε hB hκ hG n hn
    exact ⟨(hF.neg x n).trans ex.1, fun h => (hF.neg x n).trans (ex.2 h)⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨dx, hdx⟩ := ihx
    obtain ⟨dy, hdy⟩ := ihy
    refine ⟨dx + dy, fun F hF N ε B M hε hB hκ hG n hn => ?_⟩
    have hq : ∀ q ∈ Finset.HasAntidiagonal.antidiagonal n, q.1 ≤ N ∧ q.2 ≤ N := by
      intro q hq
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      omega
    refine ⟨(hF.mul x y n).trans (Finset.sup_le fun q hqm => ?_), fun hMn => (hF.mul x y n).trans
      (Finset.sup_le fun q hqm => ?_)⟩
    · obtain ⟨h1, h2⟩ := hq q hqm
      rw [pow_add]
      exact mul_le_mul' (hdx F hF N ε B M hε hB hκ hG q.1 h1).1 (hdy F hF N ε B M hε hB hκ hG q.2 h2).1
    · obtain ⟨h1, h2⟩ := hq q hqm
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.1 hqm
      have ex := hdx F hF N ε B M hε hB hκ hG q.1 h1
      have ey := hdy F hF N ε B M hε hB hκ hG q.2 h2
      rw [pow_add]
      by_cases hc : dx * M < q.1
      · calc F x q.1 * F y q.2 ≤ (B ^ dx * ε) * B ^ dy := mul_le_mul' (ex.2 hc) ey.1
          _ = B ^ dx * B ^ dy * ε := by ring
      · have hc' : dy * M < q.2 := by
          have : (dx + dy) * M = dx * M + dy * M := Nat.add_mul dx dy M
          omega
        calc F x q.1 * F y q.2 ≤ B ^ dx * (B ^ dy * ε) := mul_le_mul' ex.1 (ey.2 hc')
          _ = B ^ dx * B ^ dy * ε := by ring

private theorem apply_sum_le_of_forall_le {p : ℕ} {F : K → ℕ → ℝ≥0} (hF : IsTotalDegreeCoeffBound p F) {ι : Type*} (t : Finset ι) (f : ι → K)
    (n : ℕ) (B : ℝ≥0) (h : ∀ i ∈ t, F (f i) n ≤ B) : F (∑ i ∈ t, f i) n ≤ B := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty, hF.zero]; exact zero_le
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF.add _ _ n).trans (max_le (h a (Finset.mem_insert_self a t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem apply_mul_le_of_forall_add_eq {p : ℕ} {F : K → ℕ → ℝ≥0} (hF : IsTotalDegreeCoeffBound p F) (x y : K) (n : ℕ) (B : ℝ≥0)
    (h : ∀ i j, i + j = n → F x i * F y j ≤ B) : F (x * y) n ≤ B :=
  (hF.mul x y n).trans (Finset.sup_le fun q hq => h q.1 q.2 (Finset.HasAntidiagonal.mem_antidiagonal.1 hq))

private theorem isOneBoundedWithTailUpTo_mono {F : K → ℕ → ℝ≥0} {N : ℕ} {σ ε : ℝ≥0} {M M' : ℕ} {x : K} (hM : M ≤ M')
    (h : IsOneBoundedWithTailUpTo F N σ ε M x) : IsOneBoundedWithTailUpTo F N σ ε M' x := fun n hn =>
  ⟨(h n hn).1, (h n hn).2.1, fun h' => (h n hn).2.2 (by omega)⟩

private theorem isOneBoundedWithTailUpTo_one {p : ℕ} {F : K → ℕ → ℝ≥0} (hF : IsTotalDegreeCoeffBound p F) (N : ℕ) (σ ε : ℝ≥0) :
    IsOneBoundedWithTailUpTo F N σ ε 0 1 := by
  intro n _
  have h := hF.one n
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    refine ⟨by simpa using h, fun h' => by omega, fun h' => by omega⟩
  · rw [if_neg (by omega)] at h
    have h0' : F 1 n = 0 := le_antisymm h (zero_le)
    refine ⟨by rw [h0']; exact zero_le, fun _ => by rw [h0']; exact zero_le, fun _ => by rw [h0']; exact zero_le⟩

private theorem isOneBoundedWithTailUpTo_mul {p : ℕ} {F : K → ℕ → ℝ≥0} (hF : IsTotalDegreeCoeffBound p F) {N : ℕ} {σ ε : ℝ≥0} (hσ1 : σ ≤ 1)
    {M₁ M₂ : ℕ} {x y : K} (hx : IsOneBoundedWithTailUpTo F N σ ε M₁ x) (hy : IsOneBoundedWithTailUpTo F N σ ε M₂ y) : IsOneBoundedWithTailUpTo F N σ ε (M₁ + M₂) (x * y) := by
  intro n hn
  refine ⟨apply_mul_le_of_forall_add_eq hF x y n 1 fun i j hij => ?_, fun h1 => apply_mul_le_of_forall_add_eq hF x y n σ fun i j hij => ?_,
    fun h1 => apply_mul_le_of_forall_add_eq hF x y n ε fun i j hij => ?_⟩
  · exact mul_le_one' (hx i (by omega)).1 (hy j (by omega)).1
  · by_cases hi : 1 ≤ i
    · calc F x i * F y j ≤ σ * 1 := mul_le_mul' ((hx i (by omega)).2.1 hi) (hy j (by omega)).1
        _ = σ := mul_one σ
    · calc F x i * F y j ≤ 1 * σ := mul_le_mul' (hx i (by omega)).1 ((hy j (by omega)).2.1 (by omega))
        _ = σ := one_mul σ
  · by_cases hi : M₁ < i
    · calc F x i * F y j ≤ ε * 1 := mul_le_mul' ((hx i (by omega)).2.2 hi) (hy j (by omega)).1
        _ = ε := mul_one ε
    · calc F x i * F y j ≤ 1 * ε := mul_le_mul' (hx i (by omega)).1 ((hy j (by omega)).2.2 (by omega))
        _ = ε := one_mul ε

private theorem isOneBoundedWithTailUpTo_pow {p : ℕ} {F : K → ℕ → ℝ≥0} (hF : IsTotalDegreeCoeffBound p F) {N : ℕ} {σ ε : ℝ≥0} (hσ1 : σ ≤ 1)
    {M : ℕ} {x : K} (hx : IsOneBoundedWithTailUpTo F N σ ε M x) (m : ℕ) : IsOneBoundedWithTailUpTo F N σ ε (m * M) (x ^ m) := by
  induction m with
  | zero => rw [pow_zero, zero_mul]; exact isOneBoundedWithTailUpTo_one hF N σ ε
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact isOneBoundedWithTailUpTo_mul hF hσ1 ih hx

private theorem isOneBoundedWithTailUpTo_prod {p : ℕ} {F : K → ℕ → ℝ≥0} (hF : IsTotalDegreeCoeffBound p F) {N : ℕ} {σ ε : ℝ≥0} (hσ1 : σ ≤ 1)
    {ι : Type*} (t : Finset ι) (f : ι → K) (M : ι → ℕ) (h : ∀ i ∈ t, IsOneBoundedWithTailUpTo F N σ ε (M i) (f i)) :
    IsOneBoundedWithTailUpTo F N σ ε (∑ i ∈ t, M i) (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact isOneBoundedWithTailUpTo_one hF N σ ε
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact isOneBoundedWithTailUpTo_mul hF hσ1 (h a (Finset.mem_insert_self a t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private def affineRecurrence (p EM : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => p * affineRecurrence p EM t + EM

private theorem pow_le_max_pow_of_le_max (p : ℕ) (hp : p ≠ 0) (x ε q : ℝ≥0) (hx1 : x ≤ 1) (h : x ≤ max ε q) :
    x ^ p ≤ max ε (q ^ p) := by
  rcases le_max_iff.1 h with h | h
  · exact le_max_of_le_left ((pow_le_of_le_one (zero_le) hx1 hp).trans h)
  · exact le_max_of_le_right (pow_le_pow_left₀ (zero_le) h p)

theorem exists_isOneBoundedWithTailUpTo_of_pBasis_span {p : ℕ} [Fact p.Prime] (κ' : Set K) {e : ℕ} (s : Fin e → K)
    (hspan : ∀ c ∈ κ', ∃ a : (Fin e → Fin p) → K, (∀ I, a I ∈ κ') ∧ c = ∑ I, (∏ k, s k ^ (I k : ℕ)) * a I ^ p)
    (σ ε : ℝ≥0) (hσ : σ < 1) (hε : 0 < ε) (M₀ : ℕ) :
    ∃ Mκ : ℕ, ∀ F : K → ℕ → ℝ≥0, IsTotalDegreeCoeffBound p F → (∀ c ∈ κ', F c 0 ≤ 1) → ∀ N, (∀ k, IsOneBoundedWithTailUpTo F N σ ε M₀ (s k)) →
      ∀ c ∈ κ', IsOneBoundedWithTailUpTo F N σ ε Mκ c := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hσ1 : σ ≤ 1 := hσ.le
  set EM : ℕ := e * ((p - 1) * M₀) with hEM
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (zero_le) hσ).eventually (gt_mem_nhds hε))
  have ht₀ : σ ^ (p ^ m₀) ≤ ε :=
    (pow_le_pow_of_le_one (zero_le) hσ1 (Nat.lt_pow_self hp1).le).trans (hm₀ m₀ le_rfl).le
  refine ⟨affineRecurrence p EM m₀, fun F hF hv N hs => ?_⟩
  have hsI : ∀ I : Fin e → Fin p, IsOneBoundedWithTailUpTo F N σ ε EM (∏ k, s k ^ (I k : ℕ)) := by
    intro I
    refine isOneBoundedWithTailUpTo_mono ?_ (isOneBoundedWithTailUpTo_prod hF hσ1 Finset.univ (fun k => s k ^ (I k : ℕ))
      (fun k => (I k : ℕ) * M₀) fun k _ => isOneBoundedWithTailUpTo_pow hF hσ1 (hs k) _)
    calc ∑ k, (I k : ℕ) * M₀ ≤ ∑ _k : Fin e, (p - 1) * M₀ :=
          Finset.sum_le_sum fun k _ => Nat.mul_le_mul_right _ (by have := (I k).2; omega)
      _ = EM := by simp [hEM]
  have key : ∀ n, n ≤ N → ∀ c ∈ κ', F c n ≤ 1 ∧ (1 ≤ n → F c n ≤ σ) ∧
      ∀ t, affineRecurrence p EM t < n → F c n ≤ max ε (σ ^ (p ^ t)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro hn c hc
    obtain ⟨a, haκ, rfl⟩ := hspan c hc
    have term : ∀ I j k, j + k = n →
        F (∏ k, s k ^ (I k : ℕ)) j * F (a I ^ p) k ≤ 1 ∧
        (1 ≤ n → F (∏ k, s k ^ (I k : ℕ)) j * F (a I ^ p) k ≤ σ) ∧
        ∀ t, affineRecurrence p EM t < n → F (∏ k, s k ^ (I k : ℕ)) j * F (a I ^ p) k ≤ max ε (σ ^ (p ^ t)) := by
      intro I j k hjk
      have hX := hsI I j (by omega)
      have hfr := hF.frob (a I) k
      by_cases hd : p ∣ k
      · obtain ⟨k', rfl⟩ := hd
        rw [if_pos (dvd_mul_right p k'), Nat.mul_div_cancel_left k' hp0] at hfr
        have hk'n : k' = 0 ∨ (1 ≤ k' ∧ k' < n) := by
          rcases Nat.eq_zero_or_pos k' with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h, by have := lt_mul_left h hp1; omega⟩
        have hA1 : F (a I) k' ≤ 1 := by
          rcases hk'n with h | ⟨h1, h2⟩
          · subst h; exact hv _ (haκ I)
          · exact (ih k' h2 (by omega) _ (haκ I)).1
        have hY1 : F (a I ^ p) (p * k') ≤ 1 := hfr.trans (pow_le_one₀ (zero_le) hA1)
        have b2 : 1 ≤ n → F (∏ k, s k ^ (I k : ℕ)) j * F (a I ^ p) (p * k') ≤ σ := by
          intro h1
          by_cases hj : 1 ≤ j
          · calc _ ≤ σ * 1 := mul_le_mul' (hX.2.1 hj) hY1
              _ = σ := mul_one σ
          · have hk1 : 1 ≤ k' := by
              rcases Nat.eq_zero_or_pos k' with h | h
              · subst h; omega
              · exact h
            have hk2 : k' < n := by have := lt_mul_left hk1 hp1; omega
            have hAσ := (ih k' hk2 (by omega) _ (haκ I)).2.1 hk1
            have : F (a I ^ p) (p * k') ≤ σ :=
              hfr.trans ((pow_le_pow_left₀ (zero_le) hAσ p).trans
                (pow_le_of_le_one (zero_le) hσ1 (by omega)))
            calc _ ≤ 1 * σ := mul_le_mul' hX.1 this
              _ = σ := one_mul σ
        refine ⟨mul_le_one' hX.1 hY1, b2, fun t ht => ?_⟩
        cases t with
        | zero =>
          have h1 : 1 ≤ n := by simp [affineRecurrence] at ht; omega
          rw [pow_zero, pow_one]; exact le_max_of_le_right (b2 h1)
        | succ t =>
          by_cases hj : EM < j
          · calc _ ≤ ε * 1 := mul_le_mul' (hX.2.2 hj) hY1
              _ = ε := mul_one ε
              _ ≤ _ := le_max_left _ _
          · have ht' : affineRecurrence p EM (t + 1) = p * affineRecurrence p EM t + EM := rfl
            have hlt : p * affineRecurrence p EM t < p * k' := by omega
            have hkt : affineRecurrence p EM t < k' := Nat.lt_of_mul_lt_mul_left hlt
            have hk1 : 1 ≤ k' := by omega
            have hk2 : k' < n := by have := lt_mul_left hk1 hp1; omega
            have hA := (ih k' hk2 (by omega) _ (haκ I)).2.2 t hkt
            have hP := pow_le_max_pow_of_le_max p hp0.ne' _ ε _ hA1 hA
            rw [← pow_mul, ← pow_succ] at hP
            calc _ ≤ 1 * max ε (σ ^ p ^ (t + 1)) := mul_le_mul' hX.1 (hfr.trans hP)
              _ = _ := one_mul _
      · rw [if_neg hd] at hfr
        have h0 : F (a I ^ p) k = 0 := le_antisymm hfr (zero_le)
        rw [h0, mul_zero]
        exact ⟨zero_le, fun _ => zero_le, fun _ _ => zero_le⟩
    refine ⟨apply_sum_le_of_forall_le hF _ _ n 1 fun I _ => apply_mul_le_of_forall_add_eq hF _ _ n 1 fun j k hjk => (term I j k hjk).1,
      fun h1 => apply_sum_le_of_forall_le hF _ _ n σ fun I _ => apply_mul_le_of_forall_add_eq hF _ _ n σ fun j k hjk => (term I j k hjk).2.1 h1,
      fun t ht => apply_sum_le_of_forall_le hF _ _ n _ fun I _ => apply_mul_le_of_forall_add_eq hF _ _ n _ fun j k hjk => (term I j k hjk).2.2 t ht⟩
  intro c hc n hn
  obtain ⟨h1, h2, h3⟩ := key n hn c hc
  exact ⟨h1, h2, fun h => (h3 m₀ h).trans (max_le le_rfl ht₀)⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.TotalDegreeCoeffBound

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PowerSeriesCoeffTailBound

variable {K : Type u} [Field K] {v : Valuation K ℝ≥0}

theorem powerSeriesCoeff_mul_pow_le {θ : K →+* PowerSeries K} {Λ : ℝ≥0} (hf : GroundFieldChange.IsConvergentFamily v θ Λ) (a : K) (m : ℕ) :
    v (powerSeriesCoeff θ m a) * Λ ^ m ≤ v a := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; rw [pow_zero, mul_one]; unfold powerSeriesCoeff; rw [hf.const]
  · by_cases ha : a = 0
    · subst ha; simp [powerSeriesCoeff]
    · exact (hf.coeff_mul_pow_degree_lt a ha m h).le

theorem exists_powerSeriesCoeff_comp_tail_lt {θ : K →+* PowerSeries K} {Λ : ℝ≥0} (hf : GroundFieldChange.IsConvergentFamily v θ Λ)
    (hconv : ∀ g, Tendsto (fun m => v (PowerSeries.coeff m (θ g)) * Λ ^ m) atTop (nhds 0)) (g : K)
    (ε : ℝ≥0) (hε : 0 < ε) : ∃ N, ∀ m l, N ≤ m + l → v (powerSeriesCoeff θ m (powerSeriesCoeff θ l g)) * Λ ^ (m + l) < ε := by
  obtain ⟨L0, hL0⟩ := eventually_atTop.1 ((hconv g).eventually (gt_mem_nhds hε))
  have hΛl : ∀ l, 0 < Λ ^ l := fun l => pow_pos hf.pos l
  have hM : ∀ l, ∃ M, ∀ m ≥ M, v (powerSeriesCoeff θ m (powerSeriesCoeff θ l g)) * Λ ^ m < ε / Λ ^ l := fun l =>
    eventually_atTop.1 ((hconv (powerSeriesCoeff θ l g)).eventually (gt_mem_nhds (div_pos hε (hΛl l))))
  choose M hM using hM
  refine ⟨L0 + (Finset.range L0).sup M, fun m l hml => ?_⟩
  by_cases hl : L0 ≤ l
  · calc v (powerSeriesCoeff θ m (powerSeriesCoeff θ l g)) * Λ ^ (m + l) = (v (powerSeriesCoeff θ m (powerSeriesCoeff θ l g)) * Λ ^ m) * Λ ^ l := by ring
      _ ≤ v (powerSeriesCoeff θ l g) * Λ ^ l := mul_le_mul' (powerSeriesCoeff_mul_pow_le hf _ m) le_rfl
      _ < ε := hL0 l hl
  · have hle : M l ≤ (Finset.range L0).sup M := Finset.le_sup (f := M) (Finset.mem_range.2 (by omega))
    have hm : M l ≤ m := by omega
    rw [pow_add, ← mul_assoc]
    exact (lt_div_iff₀ (hΛl l)).1 (hM l m hm)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PowerSeriesCoeffTailBound

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

section
variable {K : Type u} [Field K]
noncomputable def doubleCoeff (Φ : K →+* PowerSeries (PowerSeries K)) (m l : ℕ) (g : K) : K :=
  PowerSeries.coeff m (PowerSeries.coeff l (Φ g))
end

variable (p : ℕ) [Fact p.Prime] (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

def RingHomDoubleSeriesBoundedAtLargerRadius : Prop :=
  ∀ (κ : Subfield Ω) (L : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p →
    (∀ c : κ, c ≠ 0 → Desingularization.restrict w L (algebraMap κ L c) = 1) →
    ∀ (N : ℕ) (τ : Fin N → L) (A : Subalgebra κ L), A.FG → (∀ i, τ i ∈ A) → PBasisAndFrobeniusFiniteness.PSpansWithin p (A : Set L) τ →
    ∀ (Φ : L →+* PowerSeries (PowerSeries L)) (Λ : ℝ≥0), 0 < Λ → (∀ g, doubleCoeff Φ 0 0 g = g) →
    (∀ g ∈ A, ∀ ε : ℝ≥0, 0 < ε → ∃ M, ∀ m l, M ≤ m + l → Desingularization.restrict w L (doubleCoeff Φ m l g) * Λ ^ (m + l) < ε) →
    (∀ c : κ, ∀ m l, 0 < m + l → Desingularization.restrict w L (doubleCoeff Φ m l (algebraMap κ L c)) * Λ ^ (m + l) < 1) →
    (∃ ρ₁ : ℝ≥0, Λ < ρ₁ ∧ ∀ i, ∃ C : ℝ≥0, ∀ m l, Desingularization.restrict w L (doubleCoeff Φ m l (τ i)) * ρ₁ ^ (m + l) ≤ C) →
    ∃ Λ' : ℝ≥0, Λ < Λ' ∧ ∀ g ∈ A, ∃ C : ℝ≥0, ∀ m l, Desingularization.restrict w L (doubleCoeff Φ m l g) * Λ' ^ (m + l) ≤ C

variable {p Ω w}

theorem iteratedTaylorSeriesBounded_of_ringHomDoubleSeriesBounded (hG : RingHomDoubleSeriesBoundedAtLargerRadius p Ω w) : IteratedTaylorSeriesBoundedAtLargerRadius p Ω w := by
  classical
  intro κ L hκ hL _ht θ Λ hfam hconv N τ _hτ hpoly A hAfg hτA hτco hspan _hfrac
  have hv1 : ∀ c : κ, c ≠ 0 → Desingularization.restrict w L (algebraMap κ L c) = 1 := hL.2.1
  have hc0 : ∀ g, powerSeriesCoeff θ 0 g = g := hfam.const
  let Φ₁ : L →+* PowerSeries (PowerSeries L) := (PowerSeries.map (PowerSeries.C : L →+* PowerSeries L)).comp θ
  have cc1 : ∀ m l g, doubleCoeff Φ₁ m l g = if m = 0 then powerSeriesCoeff θ l g else 0 := by
    intro m l g
    simp only [doubleCoeff, Φ₁, RingHom.comp_apply, PowerSeries.coeff_map, PowerSeries.coeff_C, powerSeriesCoeff]
  obtain ⟨Λ₁, hΛ₁, hB1⟩ := hG κ L hκ hv1 N τ A hAfg hτA hspan Φ₁ Λ hfam.pos
    (by intro g; rw [cc1, if_pos rfl, hc0])
    (by
      intro g _ ε hε
      obtain ⟨L0, hL0⟩ := eventually_atTop.1 ((hconv g).eventually (gt_mem_nhds hε))
      refine ⟨L0, fun m l hml => ?_⟩
      rw [cc1]
      split_ifs with hm
      · subst hm; rw [zero_add] at hml ⊢; exact hL0 l hml
      · simpa using hε)
    (by
      intro c m l hml
      rw [cc1]
      split_ifs with hm
      · subst hm
        rw [zero_add] at hml ⊢
        by_cases hc : c = 0
        · subst hc; simp [powerSeriesCoeff]
        · have hx : algebraMap κ L c ≠ 0 := by simpa using hc
          have := hfam.coeff_mul_pow_degree_lt _ hx l hml
          rwa [hv1 c hc] at this
      · simp)
    (by
      refine ⟨Λ + 1, by simp, fun i => ?_⟩
      obtain ⟨M, hM⟩ := hpoly i
      refine ⟨∑ l ∈ Finset.range (M + 1), Desingularization.restrict w L (powerSeriesCoeff θ l (τ i)) * (Λ + 1) ^ l, fun m l => ?_⟩
      rw [cc1]
      split_ifs with hm
      · subst hm
        rw [zero_add]
        by_cases hl : l ≤ M
        · exact Finset.single_le_sum (f := fun l => Desingularization.restrict w L (powerSeriesCoeff θ l (τ i)) * (Λ + 1) ^ l)
            (fun _ _ => zero_le') (Finset.mem_range.2 (by omega))
        · have : powerSeriesCoeff θ l (τ i) = 0 := hM l (by omega)
          rw [this, map_zero, zero_mul]; exact zero_le'
      · simp)
  let Φ₂ : L →+* PowerSeries (PowerSeries L) := (PowerSeries.map θ).comp θ
  have cc2 : ∀ m l g, doubleCoeff Φ₂ m l g = powerSeriesCoeff θ m (powerSeriesCoeff θ l g) := by
    intro m l g
    simp only [doubleCoeff, Φ₂, RingHom.comp_apply, PowerSeries.coeff_map, powerSeriesCoeff]
  have hsingle : ∀ a ∈ A, ∃ C : ℝ≥0, ∀ m, Desingularization.restrict w L (powerSeriesCoeff θ m a) * Λ₁ ^ m ≤ C := by
    intro a ha
    obtain ⟨C, hC⟩ := hB1 a ha
    refine ⟨C, fun m => ?_⟩
    have := hC 0 m
    rwa [cc1, if_pos rfl, zero_add] at this
  obtain ⟨Λ₂, hΛ₂, hB2⟩ := hG κ L hκ hv1 N τ A hAfg hτA hspan Φ₂ Λ hfam.pos
    (by intro g; rw [cc2, hc0, hc0])
    (by
      intro g _ ε hε
      obtain ⟨M, hM⟩ := PowerSeriesCoeffTailBound.exists_powerSeriesCoeff_comp_tail_lt hfam hconv g ε hε
      exact ⟨M, fun m l hml => by rw [cc2]; exact hM m l hml⟩)
    (by
      intro c m l hml
      rw [cc2]
      by_cases hc : c = 0
      · subst hc; simp [powerSeriesCoeff]
      · have hx : algebraMap κ L c ≠ 0 := by simpa using hc
        rcases Nat.eq_zero_or_pos l with hl | hl
        · subst hl
          rw [hc0, add_zero]
          have := hfam.coeff_mul_pow_degree_lt _ hx m (by omega)
          rwa [hv1 c hc] at this
        · calc Desingularization.restrict w L (powerSeriesCoeff θ m (powerSeriesCoeff θ l (algebraMap κ L c))) * Λ ^ (m + l)
              = (Desingularization.restrict w L (powerSeriesCoeff θ m (powerSeriesCoeff θ l (algebraMap κ L c))) * Λ ^ m) * Λ ^ l := by ring
            _ ≤ Desingularization.restrict w L (powerSeriesCoeff θ l (algebraMap κ L c)) * Λ ^ l :=
                mul_le_mul' (PowerSeriesCoeffTailBound.powerSeriesCoeff_mul_pow_le hfam _ m) le_rfl
            _ < 1 := by
                have := hfam.coeff_mul_pow_degree_lt _ hx l hl
                rwa [hv1 c hc] at this)
    (by
      refine ⟨Λ₁, hΛ₁, fun i => ?_⟩
      obtain ⟨M, hM⟩ := hpoly i
      choose Cl hCl using fun l => hsingle (powerSeriesCoeff θ l (τ i)) (hτco i l)
      refine ⟨∑ l ∈ Finset.range (M + 1), Cl l * Λ₁ ^ l, fun m l => ?_⟩
      rw [cc2]
      by_cases hl : l ≤ M
      · calc Desingularization.restrict w L (powerSeriesCoeff θ m (powerSeriesCoeff θ l (τ i))) * Λ₁ ^ (m + l)
            = (Desingularization.restrict w L (powerSeriesCoeff θ m (powerSeriesCoeff θ l (τ i))) * Λ₁ ^ m) * Λ₁ ^ l := by ring
          _ ≤ Cl l * Λ₁ ^ l := mul_le_mul' (hCl l m) le_rfl
          _ ≤ _ := Finset.single_le_sum (f := fun l => Cl l * Λ₁ ^ l) (fun _ _ => zero_le')
              (Finset.mem_range.2 (by omega))
      · have : powerSeriesCoeff θ l (τ i) = 0 := hM l (by omega)
        rw [this]; simp [powerSeriesCoeff])
  refine ⟨Λ₂, hΛ₂, fun g hg => ?_⟩
  obtain ⟨C, hC⟩ := hB2 g hg
  exact ⟨C, fun l m => by have := hC m l; rwa [cc2] at this⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.TotalDegreeCoeffBound

variable {K : Type u} [Field K]

theorem apply_sum_le_sup_of_isTotalDegreeCoeffBound {p : ℕ} {F : K → ℕ → ℝ≥0} (hF : IsTotalDegreeCoeffBound p F) {ι : Type*} (s : Finset ι) (f : ι → K) (n : ℕ) :
    F (∑ i ∈ s, f i) n ≤ s.sup (fun i => F (f i) n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hF.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (hF.add _ _ n).trans (max_le_max le_rfl ih)

theorem apply_one_le_one_of_isTotalDegreeCoeffBound {p : ℕ} {F : K → ℕ → ℝ≥0} (hF : IsTotalDegreeCoeffBound p F) (n : ℕ) : F (1 : K) n ≤ 1 :=
  (hF.one n).trans (by split_ifs <;> simp)

theorem apply_mul_le_of_isTotalDegreeCoeffBound {p : ℕ} {F : K → ℕ → ℝ≥0} (hF : IsTotalDegreeCoeffBound p F) {x y : K} {C₁ C₂ : ℝ≥0} (hx : ∀ n, F x n ≤ C₁)
    (hy : ∀ n, F y n ≤ C₂) (n : ℕ) : F (x * y) n ≤ C₁ * C₂ :=
  (hF.mul x y n).trans (Finset.sup_le fun _ _ => mul_le_mul' (hx _) (hy _))

theorem apply_pow_le_of_isTotalDegreeCoeffBound {p : ℕ} {F : K → ℕ → ℝ≥0} (hF : IsTotalDegreeCoeffBound p F) {x : K} {C : ℝ≥0} (hx : ∀ n, F x n ≤ C) (m : ℕ) :
    ∀ n, F (x ^ m) n ≤ max 1 C ^ m := by
  induction m with
  | zero => intro n; rw [pow_zero, pow_zero]; exact apply_one_le_one_of_isTotalDegreeCoeffBound hF n
  | succ m ih =>
    intro n; rw [pow_succ, pow_succ]
    exact apply_mul_le_of_isTotalDegreeCoeffBound hF ih (fun n => (hx n).trans (le_max_right _ _)) n

theorem apply_prod_le_of_isTotalDegreeCoeffBound {p : ℕ} {F : K → ℕ → ℝ≥0} (hF : IsTotalDegreeCoeffBound p F) {ι : Type*} (s : Finset ι) (f : ι → K)
    (c : ι → ℝ≥0) (hf : ∀ i ∈ s, ∀ n, F (f i) n ≤ c i) : ∀ n, F (∏ i ∈ s, f i) n ≤ ∏ i ∈ s, c i := by
  classical
  induction s using Finset.induction_on with
  | empty => intro n; rw [Finset.prod_empty, Finset.prod_empty]; exact apply_one_le_one_of_isTotalDegreeCoeffBound hF n
  | insert a s ha ih =>
    intro n; rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact apply_mul_le_of_isTotalDegreeCoeffBound hF (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) n

theorem exists_one_le_bound_of_tendsto_zero (f : ℕ → ℝ≥0) (h : Tendsto f atTop (nhds 0)) : ∃ B, 1 ≤ B ∧ ∀ n, f n ≤ B := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (zero_lt_one' ℝ≥0)))
  refine ⟨max 1 ((Finset.range n₀).sup f), le_max_left _ _, fun n => ?_⟩
  by_cases hn : n < n₀
  · exact le_max_of_le_right (Finset.le_sup (f := f) (Finset.mem_range.2 hn))
  · exact le_max_of_le_left (hn₀ n (by omega)).le

theorem exists_one_lt_mul_le_pow_le (Λ ρ₀ σ₀ σ' : ℝ≥0) (hΛ : 0 < Λ) (hρ₀ : Λ < ρ₀) (hσ : σ₀ < σ') (M : ℕ) :
    ∃ r : ℝ≥0, 1 < r ∧ Λ * r ≤ ρ₀ ∧ r ^ M ≤ 2 ∧ σ₀ * r ^ M ≤ σ' := by
  have h1 : ∀ᶠ r in nhds (1 : ℝ≥0), r ^ M < 2 := by
    have := (continuous_pow M).tendsto (1 : ℝ≥0)
    rw [one_pow] at this
    exact this.eventually (gt_mem_nhds (by norm_num))
  have h2 : ∀ᶠ r in nhds (1 : ℝ≥0), σ₀ * r ^ M < σ' := by
    have : Tendsto (fun r : ℝ≥0 => σ₀ * r ^ M) (nhds 1) (nhds (σ₀ * 1 ^ M)) :=
      (continuous_const.mul (continuous_pow M)).tendsto 1
    rw [one_pow, mul_one] at this
    exact this.eventually (gt_mem_nhds hσ)
  have h3 : ∀ᶠ r in nhds (1 : ℝ≥0), r < ρ₀ / Λ := eventually_lt_nhds ((one_lt_div hΛ).2 hρ₀)
  obtain ⟨r, ⟨⟨hr1, hr2⟩, hr3⟩, hr4⟩ :=
    ((((h1.and h2).and h3).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi (1 : ℝ≥0)) (a := 1))).exists
  refine ⟨r, hr4, ?_, hr1.le, hr2.le⟩
  have : Λ * r ≤ Λ * (ρ₀ / Λ) := mul_le_mul' le_rfl hr3.le
  rwa [mul_div_cancel₀ _ hΛ.ne'] at this

theorem isBoundedWithTailUpTo_mono {F : K → ℕ → ℝ≥0} {N : ℕ} {C C' ε : ℝ≥0} {M M' : ℕ} {x : K} (h : IsBoundedWithTailUpTo F N C ε M x)
    (hC : C ≤ C') (hM : M ≤ M') : IsBoundedWithTailUpTo F N C' ε M' x := by
  intro n hn
  obtain ⟨h1, h2⟩ := h n hn
  exact ⟨h1.trans hC, fun hn' => (h2 (lt_of_le_of_lt hM hn')).trans (mul_le_mul' hC le_rfl)⟩

theorem weighted_zero (F : K → ℕ → ℝ≥0) (ρ : ℝ≥0) (x : K) : weighted F ρ x 0 = F x 0 := by simp [weighted]

theorem exists_larger_radius_bounded_on_subringClosure {p : ℕ} [Fact p.Prime] (F : K → ℕ → ℝ≥0) (hF : IsTotalDegreeCoeffBound p F) (κ' : Set K) (G : Finset K) {e : ℕ}
    (s : Fin e → K) (hsκ : ∀ k, s k ∈ κ') (hsG : ∀ k, s k ∈ G)
    (hspanκ : ∀ c ∈ κ', ∃ a : (Fin e → Fin p) → K, (∀ I, a I ∈ κ') ∧ c = ∑ I, (∏ k, s k ^ (I k : ℕ)) * a I ^ p)
    (hv : ∀ c ∈ κ', F c 0 ≤ 1) {N : ℕ} (τ : Fin N → K)
    (hspanG : ∀ g ∈ G, ∃ a : (Fin N → Fin p) → K, (∀ I, a I ∈ Subring.closure (κ' ∪ (G : Set K))) ∧
      g = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * a I ^ p)
    (Λ : ℝ≥0) (hΛ : 0 < Λ) (htail : ∀ g ∈ G, Tendsto (fun n => F g n * Λ ^ n) atTop (nhds 0))
    (hsm : ∀ k n, 1 ≤ n → F (s k) n * Λ ^ n < 1) (ρ₁ : ℝ≥0) (hρ₁ : Λ < ρ₁)
    (hτb : ∀ i, ∃ C : ℝ≥0, ∀ n, F (τ i) n * ρ₁ ^ n ≤ C) :
    ∃ Λ' : ℝ≥0, Λ < Λ' ∧ ∀ x ∈ Subring.closure (κ' ∪ (G : Set K)), ∃ C : ℝ≥0, ∀ n, F x n * Λ' ^ n ≤ C := by
  classical
  have hp := (Fact.out : p.Prime)
  choose! a haA hga using hspanG
  have hdeg : ∀ g ∈ G, ∀ I, ∃ d : ℕ, ∀ {p' : ℕ} (F' : K → ℕ → ℝ≥0), IsTotalDegreeCoeffBound p' F' →
      ∀ (N' : ℕ) (ε B : ℝ≥0) (M : ℕ), ε ≤ 1 → 1 ≤ B →
      (∀ c ∈ κ', IsBoundedWithTailUpTo F' N' 1 ε M c) → (∀ g ∈ (G : Set K), IsBoundedWithTailUpTo F' N' B ε M g) → IsBoundedWithTailUpTo F' N' (B ^ d) ε (d * M) (a g I) :=
    fun g hg I => isBoundedWithTailUpTo_of_mem_subringClosure κ' (G : Set K) (a g I) (haA g hg I)
  choose! dd hdd using hdeg
  set D : ℕ := G.sup (fun g => Finset.univ.sup (dd g)) with hD
  have hdD : ∀ g ∈ G, ∀ I, dd g I ≤ D := fun g hg I =>
    le_trans (Finset.le_sup (f := dd g) (Finset.mem_univ I))
      (Finset.le_sup (f := fun g => Finset.univ.sup (dd g)) hg)
  choose Cτi hCτi using hτb
  set Cτ : ℝ≥0 := max 1 (Finset.univ.sup Cτi) with hCτ
  have hCτ1 : 1 ≤ Cτ := le_max_left _ _
  have hτC : ∀ i n, weighted F ρ₁ (τ i) n ≤ Cτ := fun i n =>
    (hCτi i n).trans (le_max_of_le_right (Finset.le_sup (f := Cτi) (Finset.mem_univ i)))
  set T : ℝ≥0 := (Cτ ^ (p - 1)) ^ N with hT
  have hmon : ∀ (I : Fin N → Fin p) n, weighted F ρ₁ (∏ i, τ i ^ (I i : ℕ)) n ≤ T := by
    intro I n
    have hw := hF.weighted ρ₁
    have := apply_prod_le_of_isTotalDegreeCoeffBound hw Finset.univ (fun i => τ i ^ (I i : ℕ)) (fun _ => Cτ ^ (p - 1))
      (fun i _ n => (apply_pow_le_of_isTotalDegreeCoeffBound hw (hτC i) _ n).trans (by
        rw [max_eq_right hCτ1]
        exact pow_le_pow_right₀ hCτ1 (by have := (I i).2; omega))) n
    simpa [Finset.prod_const, hT] using this
  obtain ⟨ρ₀, hΛρ₀, hρ₀ρ₁⟩ := exists_between hρ₁
  have hρ₁0 : 0 < ρ₁ := hΛ.trans hρ₁
  set qq : ℝ≥0 := ρ₀ / ρ₁ with hqq
  have hq1 : qq < 1 := (div_lt_one hρ₁0).2 hρ₀ρ₁
  have hρ₀eq : ρ₀ = ρ₁ * qq := by rw [hqq, mul_div_cancel₀ _ hρ₁0.ne']
  have hmonρ : ∀ ρ ≤ ρ₀, ∀ (I : Fin N → Fin p) j, weighted F ρ (∏ i, τ i ^ (I i : ℕ)) j ≤ T * qq ^ j := by
    intro ρ hρ I j
    unfold weighted
    calc F (∏ i, τ i ^ (I i : ℕ)) j * ρ ^ j ≤ F (∏ i, τ i ^ (I i : ℕ)) j * ρ₀ ^ j :=
          mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hρ j)
      _ = (F (∏ i, τ i ^ (I i : ℕ)) j * ρ₁ ^ j) * qq ^ j := by rw [hρ₀eq, mul_pow]; ring
      _ ≤ T * qq ^ j := mul_le_mul' (hmon I j) le_rfl
  have hbg : ∀ g ∈ G, ∃ B, 1 ≤ B ∧ ∀ n, F g n * Λ ^ n ≤ B := fun g hg => exists_one_le_bound_of_tendsto_zero _ (htail g hg)
  choose! Bg _hBg1 hBg using hbg
  set B₀ : ℝ≥0 := max 1 (G.sup Bg) with hB₀def
  have hB₀ : ∀ g ∈ G, ∀ n, F g n * Λ ^ n ≤ B₀ := fun g hg n =>
    (hBg g hg n).trans (le_max_of_le_right (Finset.le_sup (f := Bg) hg))
  set B : ℝ≥0 := 2 * B₀ with hBdef
  have hB1 : 1 ≤ B := by
    have : (1 : ℝ≥0) ≤ B₀ := le_max_left _ _
    calc (1 : ℝ≥0) ≤ B₀ := this
      _ ≤ 2 * B₀ := le_mul_of_one_le_left zero_le (by norm_num)
  obtain ⟨σ₀, hσ₀1, hσ₀⟩ := UniformRadiusMargin.exists_lt_one_uniform_bound (ι := Fin e) (fun k m => F (s k) m) Λ
    (fun k m hm => hsm k m hm) (fun k => htail _ (hsG k))
  obtain ⟨σ', hσ₀σ', hσ'1⟩ := exists_between hσ₀1
  set Q : ℝ≥0 := T * (B ^ D) ^ p with hQ
  set ε : ℝ≥0 := min (min 1 σ') (1 / (Q + 1)) with hεdef
  have hε0 : 0 < ε := lt_min (lt_min one_pos (lt_of_le_of_lt zero_le hσ₀σ')) (by positivity)
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hεσ : ε ≤ σ' := (min_le_left _ _).trans (min_le_right _ _)
  have hQε : Q * ε ≤ 1 := by
    calc Q * ε ≤ Q * (1 / (Q + 1)) := mul_le_mul' le_rfl (min_le_right _ _)
      _ ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]
        exact le_self_add
  have hcontr : ∀ x : ℝ≥0, x ≤ B ^ D * ε → T * x ^ p ≤ ε := by
    intro x hx
    have hεp : ε ^ p ≤ ε * ε := by
      rw [← pow_two]; exact pow_le_pow_of_le_one zero_le hε1 hp.two_le
    calc T * x ^ p ≤ T * (B ^ D * ε) ^ p := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hx p)
      _ = Q * ε ^ p := by rw [hQ, mul_pow]; ring
      _ ≤ Q * (ε * ε) := mul_le_mul' le_rfl hεp
      _ = (Q * ε) * ε := by ring
      _ ≤ 1 * ε := mul_le_mul' hQε le_rfl
      _ = ε := one_mul ε
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1
    (((tendsto_pow_atTop_nhds_zero_of_lt_one zero_le hq1).const_mul Q).eventually
      (gt_mem_nhds (by rw [mul_zero]; exact hε0)))
  have hM : ∀ g ∈ G, ∃ M, ∀ n ≥ M, F g n * Λ ^ n < ε / 2 := fun g hg =>
    eventually_atTop.1 ((htail g hg).eventually (gt_mem_nhds (by positivity)))
  choose! Mg hMg using hM
  set M₀ : ℕ := G.sup Mg with hM₀
  obtain ⟨Mκ, hMκ⟩ := exists_isOneBoundedWithTailUpTo_of_pBasis_span (p := p) κ' s hspanκ σ' ε hσ'1 hε0 M₀
  set Mm : ℕ := max M₀ Mκ with hMm
  set X : ℕ := p * (D * Mm + 1) with hX
  set M₂ : ℕ := X + J₀ with hM₂
  obtain ⟨r, hr1, hrρ₀, hr2, hrσ⟩ := exists_one_lt_mul_le_pow_le Λ ρ₀ σ₀ σ' hΛ hΛρ₀ hσ₀σ' M₂
  set ρ : ℝ≥0 := Λ * r with hρdef
  have hρ : Λ < ρ := lt_mul_of_one_lt_right hΛ hr1
  have hwρ : ∀ x n, weighted F ρ x n = F x n * Λ ^ n * r ^ n := by
    intro x n; unfold weighted; rw [hρdef, mul_pow, mul_assoc]
  have hW : IsTotalDegreeCoeffBound p (weighted F ρ) := hF.weighted ρ
  have hv' : ∀ c ∈ κ', weighted F ρ c 0 ≤ 1 := fun c hc => by rw [weighted_zero]; exact hv c hc
  have mk : ∀ L : ℕ, (∀ i ≤ L, (∀ g ∈ G, weighted F ρ g i ≤ B ∧ (M₀ < i → weighted F ρ g i ≤ ε)) ∧
      (∀ k, 1 ≤ i → weighted F ρ (s k) i ≤ σ')) →
      (∀ g ∈ (G : Set K), IsBoundedWithTailUpTo (weighted F ρ) L B ε Mm g) ∧ (∀ c ∈ κ', IsBoundedWithTailUpTo (weighted F ρ) L 1 ε Mm c) := by
    intro L hL
    have hsG3 : ∀ k, IsOneBoundedWithTailUpTo (weighted F ρ) L σ' ε M₀ (s k) := by
      intro k i hi
      refine ⟨?_, fun h1 => (hL i hi).2 k h1, fun hm => ((hL i hi).1 (s k) (hsG k)).2 hm⟩
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0; rw [weighted_zero]; exact hv _ (hsκ k)
      · exact ((hL i hi).2 k h0).trans hσ'1.le
    refine ⟨fun g hg i hi => ?_, fun c hc i hi => ?_⟩
    · obtain ⟨h1, h2⟩ := (hL i hi).1 g hg
      exact ⟨h1, fun hm => (h2 (lt_of_le_of_lt (le_max_left _ _) hm)).trans (le_mul_of_one_le_left zero_le hB1)⟩
    · obtain ⟨h1, -, h3⟩ := hMκ (weighted F ρ) hW hv' L hsG3 c hc i hi
      exact ⟨h1, fun hm => by rw [one_mul]; exact h3 (lt_of_le_of_lt (le_max_right _ _) hm)⟩
  have key : ∀ n, (∀ g ∈ G, weighted F ρ g n ≤ B ∧ (M₀ < n → weighted F ρ g n ≤ ε)) ∧
      (∀ k, 1 ≤ n → weighted F ρ (s k) n ≤ σ') := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    by_cases hn : n ≤ M₂
    · have hrn : r ^ n ≤ r ^ M₂ := pow_le_pow_right₀ hr1.le hn
      have hr : r ^ n ≤ 2 := hrn.trans hr2
      refine ⟨fun g hg => ⟨?_, fun hMn => ?_⟩, fun k hk => ?_⟩
      · rw [hwρ]
        calc F g n * Λ ^ n * r ^ n ≤ B₀ * 2 := mul_le_mul' (hB₀ g hg n) hr
          _ = B := by rw [hBdef]; ring
      · rw [hwρ]
        have hMgn : Mg g ≤ n := le_trans (Finset.le_sup (f := Mg) hg) hMn.le
        calc F g n * Λ ^ n * r ^ n ≤ (ε / 2) * 2 := mul_le_mul' (hMg g hg n hMgn).le hr
          _ = ε := by field_simp
      · rw [hwρ]
        calc F (s k) n * Λ ^ n * r ^ n ≤ σ₀ * r ^ M₂ := mul_le_mul' (hσ₀ k n hk) hrn
          _ ≤ σ' := hrσ
    · push_neg at hn
      obtain ⟨hGenv, hκenv⟩ := mk (n - 1) (fun i hi => ih i (by omega))
      have haenv : ∀ g ∈ G, ∀ I, IsBoundedWithTailUpTo (weighted F ρ) (n - 1) (B ^ D) ε (D * Mm) (a g I) := fun g hg I =>
        isBoundedWithTailUpTo_mono (hdd g hg I (weighted F ρ) hW (n - 1) ε B Mm hε1 hB1 hκenv hGenv)
          (pow_le_pow_right₀ hB1 (hdD g hg I)) (Nat.mul_le_mul_right _ (hdD g hg I))
      have hgen : ∀ g ∈ G, weighted F ρ g n ≤ ε := by
        intro g hg
        rw [hga g hg]
        refine (apply_sum_le_sup_of_isTotalDegreeCoeffBound hW _ _ n).trans (Finset.sup_le fun I _ => ?_)
        refine (hW.mul _ _ n).trans (Finset.sup_le fun q hq => ?_)
        have hqn := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
        have hfr := hW.frob (a g I) q.2
        split_ifs at hfr with hdvd
        · have hk : q.2 / p ≤ n - 1 := by
            rcases Nat.eq_zero_or_pos q.2 with h0 | h0
            · rw [h0, Nat.zero_div]; exact Nat.zero_le _
            · have := Nat.div_lt_self h0 hp.one_lt
              omega
          have henv := haenv g hg I (q.2 / p) hk
          have hτq := hmonρ ρ hrρ₀ I q.1
          calc weighted F ρ (∏ i, τ i ^ (I i : ℕ)) q.1 * weighted F ρ (a g I ^ p) q.2
              ≤ (T * qq ^ q.1) * weighted F ρ (a g I) (q.2 / p) ^ p := mul_le_mul' hτq hfr
            _ ≤ ε := by
              by_cases hj : J₀ ≤ q.1
              · calc (T * qq ^ q.1) * weighted F ρ (a g I) (q.2 / p) ^ p ≤ (T * qq ^ q.1) * (B ^ D) ^ p :=
                      mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le henv.1 p)
                  _ = Q * qq ^ q.1 := by rw [hQ]; ring
                  _ ≤ ε := (hJ₀ q.1 hj).le
              · have hbig : D * Mm < q.2 / p := by
                  obtain ⟨t, ht⟩ := hdvd
                  have hXq : X < q.2 := by omega
                  rw [ht, Nat.mul_div_cancel_left t hp.pos]
                  rw [ht, hX] at hXq
                  have := Nat.lt_of_mul_lt_mul_left hXq
                  omega
                calc (T * qq ^ q.1) * weighted F ρ (a g I) (q.2 / p) ^ p
                    ≤ T * weighted F ρ (a g I) (q.2 / p) ^ p :=
                      mul_le_mul' (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hq1.le)) le_rfl
                  _ ≤ ε := hcontr _ (henv.2 hbig)
        · calc weighted F ρ (∏ i, τ i ^ (I i : ℕ)) q.1 * weighted F ρ (a g I ^ p) q.2
              ≤ weighted F ρ (∏ i, τ i ^ (I i : ℕ)) q.1 * 0 := mul_le_mul' le_rfl hfr
            _ = 0 := mul_zero _
            _ ≤ ε := zero_le
      exact ⟨fun g hg => ⟨(hgen g hg).trans (hε1.trans hB1), fun _ => hgen g hg⟩,
        fun k _ => (hgen (s k) (hsG k)).trans hεσ⟩
  refine ⟨ρ, hρ, fun x hx => ?_⟩
  obtain ⟨d, hd⟩ := isBoundedWithTailUpTo_of_mem_subringClosure κ' (G : Set K) x hx
  refine ⟨B ^ d, fun n => ?_⟩
  obtain ⟨hGenv, hκenv⟩ := mk n (fun i _ => key i)
  exact (hd (weighted F ρ) hW n ε B Mm hε1 hB1 hκenv hGenv n le_rfl).1

theorem totalDegreeCoeffSup_mul_pow_le (v : Valuation K ℝ≥0) (f : PowerSeries (PowerSeries K)) (n : ℕ) (ρ B : ℝ≥0) (hρ : 0 < ρ)
    (h : ∀ m l, m + l = n → v (PowerSeries.coeff m (PowerSeries.coeff l f)) * ρ ^ n ≤ B) :
    totalDegreeCoeffSup v f n * ρ ^ n ≤ B := by
  have hρn : 0 < ρ ^ n := pow_pos hρ n
  rw [← le_div_iff₀ hρn]
  exact Finset.sup_le fun q hq =>
    (le_div_iff₀ hρn).2 (h q.1 q.2 (Finset.HasAntidiagonal.mem_antidiagonal.1 hq))

theorem totalDegreeCoeffSup_mul_pow_lt_one (v : Valuation K ℝ≥0) (f : PowerSeries (PowerSeries K)) (n : ℕ) (ρ : ℝ≥0) (hρ : 0 < ρ)
    (h : ∀ m l, m + l = n → v (PowerSeries.coeff m (PowerSeries.coeff l f)) * ρ ^ n < 1) :
    totalDegreeCoeffSup v f n * ρ ^ n < 1 := by
  have hρn : 0 < ρ ^ n := pow_pos hρ n
  rw [← lt_div_iff₀ hρn]
  unfold totalDegreeCoeffSup
  rw [Finset.sup_lt_iff (by positivity)]
  intro q hq
  exact (lt_div_iff₀ hρn).2 (h q.1 q.2 (Finset.HasAntidiagonal.mem_antidiagonal.1 hq))

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.TotalDegreeCoeffBound

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.TotalDegreeCoeffBound

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem ringHomDoubleSeriesBoundedAtLargerRadius : RingHomDoubleSeriesBoundedAtLargerRadius p Ω w := by
  classical
  intro κ L hκ hv1 N τ A hAfg hτA hspan Φ Λ hΛ hconst htails hmarg hτbd
  obtain ⟨ρ₁, hρ₁, hτb⟩ := hτbd
  set v := Desingularization.restrict w L with hvdef
  have hκ' : PBasisAndFrobeniusFiniteness.IsFrobeniusFinite p κ := hκ
  obtain ⟨e, s0, hs⟩ := (PBasisAndFrobeniusFiniteness.PBasisComponents.hasUniquePDegreeOfFrobeniusFinite.{u} p κ hκ').1
  obtain ⟨G0, hG0⟩ := hAfg
  let s : Fin e → L := fun k => algebraMap κ L (s0 k)
  let κ' : Set L := Set.range (algebraMap κ L)
  let G : Finset L := G0 ∪ Finset.univ.image s
  have hAcl : ∀ x ∈ A, x ∈ Subring.closure (κ' ∪ (G : Set L)) := by
    intro x hx
    have h1 : x ∈ (Algebra.adjoin κ (G0 : Set L)).toSubring := by rw [hG0]; exact hx
    rw [Algebra.adjoin_eq_ring_closure] at h1
    refine Subring.closure_mono ?_ h1
    intro y hy
    rcases hy with hy | hy
    · exact Or.inl hy
    · exact Or.inr (Finset.mem_coe.2 (Finset.mem_union_left _ hy))
  have hGA : ∀ g ∈ G, g ∈ A := by
    intro g hg
    rcases Finset.mem_union.1 hg with hg | hg
    · rw [← hG0]; exact Algebra.subset_adjoin hg
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hg
      exact A.algebraMap_mem _
  let F : L → ℕ → ℝ≥0 := fun x n => totalDegreeCoeffSup v (Φ x) n
  have hF : IsTotalDegreeCoeffBound p F := isTotalDegreeCoeffBound_totalDegreeCoeffSup p v Φ
  have hF0 : ∀ x, F x 0 = v x := by
    intro x
    show totalDegreeCoeffSup v (Φ x) 0 = v x
    rw [totalDegreeCoeffSup_zero]
    have := hconst x
    unfold doubleCoeff at this
    rw [this]
  obtain ⟨Λ', hΛ', hB⟩ := exists_larger_radius_bounded_on_subringClosure F hF κ' G s (fun k => ⟨s0 k, rfl⟩)
    (fun k => Finset.mem_union_right _ (Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩))
    (by
      rintro c ⟨c0, rfl⟩
      obtain ⟨b, hb⟩ := (hs c0).exists
      refine ⟨fun I => algebraMap κ L (b I), fun I => ⟨b I, rfl⟩, ?_⟩
      rw [hb]
      simp [map_sum, map_prod, PBasisAndFrobeniusFiniteness.pMonomial, s])
    (by
      rintro c ⟨c0, rfl⟩
      rw [hF0]
      by_cases h : c0 = 0
      · rw [h, map_zero, map_zero]; exact zero_le
      · exact (hv1 c0 h).le)
    τ
    (by
      intro g hg
      obtain ⟨a, haA, hga⟩ := hspan g (hGA g hg)
      exact ⟨a, fun I => hAcl _ (haA I), by simpa [PBasisAndFrobeniusFiniteness.pMonomial] using hga⟩)
    Λ hΛ
    (by
      intro g hg
      rw [tendsto_order]
      refine ⟨fun a ha => absurd ha (by simp), fun ε hε => ?_⟩
      obtain ⟨M, hM⟩ := htails g (hGA g hg) (ε / 2) (by positivity)
      refine eventually_atTop.2 ⟨M, fun n hn => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
      exact totalDegreeCoeffSup_mul_pow_le v (Φ g) n Λ (ε / 2) hΛ fun m l hml => by rw [← hml]; exact (hM m l (by omega)).le)
    (by
      intro k n hn
      exact totalDegreeCoeffSup_mul_pow_lt_one v (Φ (s k)) n Λ hΛ fun m l hml => by
        have := hmarg (s0 k) m l (by omega)
        rw [← hml]; exact this)
    ρ₁ hρ₁
    (by
      intro i
      obtain ⟨C, hC⟩ := hτb i
      exact ⟨C, fun n => totalDegreeCoeffSup_mul_pow_le v (Φ (τ i)) n ρ₁ C (hΛ.trans hρ₁) fun m l hml => by
        rw [← hml]; exact hC m l⟩)
  refine ⟨Λ', hΛ', fun g hg => ?_⟩
  obtain ⟨C, hC⟩ := hB g (hAcl g hg)
  exact ⟨C, fun m l => (mul_le_mul' (coeff_coeff_le_totalDegreeCoeffSup v (Φ g) m l) le_rfl).trans (hC (m + l))⟩

theorem iteratedTaylorSeriesBoundedAtLargerRadius : IteratedTaylorSeriesBoundedAtLargerRadius p Ω w := iteratedTaylorSeriesBounded_of_ringHomDoubleSeriesBounded ringHomDoubleSeriesBoundedAtLargerRadius

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
