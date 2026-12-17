import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.KrasnerApproximationOfUnstableDiscs
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.HassePartialSums
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.KrasnerLemma
open scoped NNReal
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace PowerSpanApproximation

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

section
variable (F : Subfield Ω) (e : ℕ → Ω)

def InSpan (n : ℕ) (y : Ω) : Prop := ∃ a : ℕ → Ω, (∀ i, a i ∈ F) ∧ y = ∑ i ∈ Finset.range n, a i * e i

variable {F e}

lemma inSpan_zero (n : ℕ) : InSpan F e n 0 := ⟨fun _ => 0, fun _ => F.zero_mem, by simp⟩

lemma inSpan_add {n : ℕ} {x y : Ω} (hx : InSpan F e n x) (hy : InSpan F e n y) : InSpan F e n (x + y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  refine ⟨fun i => a i + b i, fun i => F.add_mem (ha i) (hb i), ?_⟩
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma inSpan_mul {n : ℕ} {c x : Ω} (hc : c ∈ F) (hx : InSpan F e n x) : InSpan F e n (c * x) := by
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨fun i => c * a i, fun i => F.mul_mem hc (ha i), ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma inSpan_sub {n : ℕ} {x y : Ω} (hx : InSpan F e n x) (hy : InSpan F e n y) : InSpan F e n (x - y) := by
  have := inSpan_add hx (inSpan_mul (F.neg_mem F.one_mem) hy)
  rwa [neg_one_mul, ← sub_eq_add_neg] at this

lemma inSpan_succ_of_inSpan {n : ℕ} {y : Ω} (hy : InSpan F e n y) : InSpan F e (n + 1) y := by
  obtain ⟨a, ha, rfl⟩ := hy
  refine ⟨fun i => if i < n then a i else 0, fun i => by dsimp only; split_ifs; exacts [ha i, F.zero_mem], ?_⟩
  rw [Finset.sum_range_succ]
  simp only [lt_irrefl, if_false, zero_mul, add_zero]
  exact Finset.sum_congr rfl (fun i hi => by rw [if_pos (Finset.mem_range.1 hi)])

lemma inSpan_basis_of_lt {n i : ℕ} (hi : i < n) : InSpan F e n (e i) := by
  classical
  refine ⟨fun j => if j = i then 1 else 0, fun j => by dsimp only; split_ifs; exacts [F.one_mem, F.zero_mem], ?_⟩
  simp [ite_mul, Finset.mem_range.2 hi]

lemma exists_inSpan_sub_of_inSpan_succ {n : ℕ} {y : Ω} (hy : InSpan F e (n + 1) y) : ∃ c ∈ F, InSpan F e n (y - c * e n) := by
  obtain ⟨a, ha, rfl⟩ := hy
  exact ⟨a n, ha n, a, ha, by rw [Finset.sum_range_succ]; ring⟩

lemma inSpan_succ_of_inSpan_sub {n : ℕ} {y c : Ω} (hc : c ∈ F) (hy : InSpan F e n (y - c * e n)) : InSpan F e (n + 1) y := by
  have := inSpan_add (inSpan_succ_of_inSpan hy) (inSpan_mul hc (inSpan_basis_of_lt (F := F) (e := e) (Nat.lt_succ_self n)))
  rwa [sub_add_cancel] at this

theorem inSpan_of_forall_approx
    (hF : ∀ x : ℕ → Ω, (∀ k, x k ∈ F) →
      (∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, w (x m - x n) < ε) →
      ∃ y ∈ F, ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n ≥ N, w (x n - y) < ε) :
    ∀ (n : ℕ) (y : Ω), (∀ ε : ℝ≥0, 0 < ε → ∃ v, InSpan F e n v ∧ w (y - v) < ε) → InSpan F e n y := by
  intro n
  induction n with
  | zero =>
    intro y hy
    have hy0 : y = 0 := by
      by_contra h
      obtain ⟨v, ⟨a, -, hv⟩, hlt⟩ := hy (w y) ((Valuation.pos_iff w).2 h)
      simp only [Finset.range_zero, Finset.sum_empty] at hv
      rw [hv, sub_zero] at hlt
      exact lt_irrefl _ hlt
    rw [hy0]; exact inSpan_zero 0
  | succ n ih =>
    intro y hy
    by_cases hA : ∀ ε : ℝ≥0, 0 < ε → ∃ v, InSpan F e n v ∧ w (e n - v) < ε
    · have hen := ih (e n) hA
      have hdown : ∀ v, InSpan F e (n + 1) v → InSpan F e n v := by
        intro v hv
        obtain ⟨c, hc, hvc⟩ := exists_inSpan_sub_of_inSpan_succ hv
        have := inSpan_add hvc (inSpan_mul hc hen)
        rwa [sub_add_cancel] at this
      apply inSpan_succ_of_inSpan
      apply ih y
      intro ε hε
      obtain ⟨v, hv, hlt⟩ := hy ε hε
      exact ⟨v, hdown v hv, hlt⟩
    · push Not at hA
      obtain ⟨δ, hδ, hδv⟩ := hA
      have hkey : ∀ c ∈ F, ∀ v, InSpan F e n v → w c * δ ≤ w (c * e n + v) := by
        intro c hc v hv
        by_cases hc0 : c = 0
        · rw [hc0, map_zero, zero_mul]; exact zero_le
        · have hv' : InSpan F e n (-c⁻¹ * v) := inSpan_mul (F.neg_mem (F.inv_mem hc)) hv
          have heq : c * e n + v = c * (e n - (-c⁻¹ * v)) := by field_simp; ring
          rw [heq, map_mul]
          exact mul_le_mul_right (hδv _ hv') _
      have hen0 : 0 < w (e n) := by
        have := hδv 0 (inSpan_zero n)
        rw [sub_zero] at this
        exact lt_of_lt_of_le hδ this
      have hy' : ∀ k : ℕ, ∃ c v, c ∈ F ∧ InSpan F e n (v - c * e n) ∧ w (y - v) < 1 / ((k : ℝ≥0) + 1) := by
        intro k
        obtain ⟨v, hv, hlt⟩ := hy (1 / ((k : ℝ≥0) + 1)) (by positivity)
        obtain ⟨c, hc, hvc⟩ := exists_inSpan_sub_of_inSpan_succ hv
        exact ⟨c, v, hc, hvc, hlt⟩
      choose C V hC hV hyV using hy'
      have hsmall : ∀ η : ℝ≥0, 0 < η → ∃ N : ℕ, ∀ k ≥ N, 1 / ((k : ℝ≥0) + 1) < η := by
        intro η hη
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
        refine ⟨N, fun k hk => lt_of_le_of_lt ?_ hN⟩
        apply one_div_le_one_div_of_le (by positivity)
        have hk' : (N : ℝ≥0) ≤ k := by exact_mod_cast hk
        gcongr
      have hcau : ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ m ≥ N, ∀ k ≥ N, w (C m - C k) < ε := by
        intro ε hε
        obtain ⟨N, hN⟩ := hsmall (ε * δ) (mul_pos hε hδ)
        refine ⟨N, fun m hm k hk => ?_⟩
        have h1 := hkey (C m - C k) (F.sub_mem (hC m) (hC k)) _ (inSpan_sub (hV m) (hV k))
        have heq : (C m - C k) * e n + ((V m - C m * e n) - (V k - C k * e n)) = (y - V k) - (y - V m) := by ring
        rw [heq] at h1
        have h2 : w ((y - V k) - (y - V m)) < ε * δ :=
          lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (lt_trans (hyV k) (hN k hk)) (lt_trans (hyV m) (hN m hm)))
        exact lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2) zero_le
      obtain ⟨a, haF, hlim⟩ := hF C hC hcau
      apply inSpan_succ_of_inSpan_sub haF
      apply ih
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := hsmall ε hε
      obtain ⟨N₂, hN₂⟩ := hlim (ε / w (e n)) (div_pos hε hen0)
      refine ⟨V (max N₁ N₂) - C (max N₁ N₂) * e n, hV _, ?_⟩
      have heq : y - a * e n - (V (max N₁ N₂) - C (max N₁ N₂) * e n) =
          (y - V (max N₁ N₂)) + (C (max N₁ N₂) - a) * e n := by ring
      rw [heq]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_trans (hyV _) (hN₁ _ (le_max_left _ _))) ?_)
      rw [map_mul]
      exact (lt_div_iff₀ hen0).1 (hN₂ _ (le_max_right _ _))

end

theorem exists_tendsto_of_cauchy_mem_closureSubfield (hc : ThickLocalUniformization.IsCompleteValuation w) {κ : Subfield Ω} (l : IntermediateField κ Ω) :
    ∀ x : ℕ → Ω, (∀ k, x k ∈ closureSubfield w (l : Set Ω)) →
      (∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, w (x m - x n) < ε) →
      ∃ y ∈ closureSubfield w (l : Set Ω), ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n ≥ N, w (x n - y) < ε := by
  intro x hx hcau
  obtain ⟨y, hy⟩ := hc x hcau
  refine ⟨y, Subfield.subset_closure ?_, hy⟩
  intro ε hε
  obtain ⟨N, hN⟩ := hy ε hε
  obtain ⟨g, hg, hxg⟩ := StrassmannPreparation.exists_mem_sub_lt_of_mem_closureSubfield w l (hx N) ε hε
  refine ⟨g, hg, ?_⟩
  have heq : y - g = (x N - g) - (x N - y) := by ring
  rw [heq]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hxg (hN N le_rfl))

end PowerSpanApproximation

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace PowerSpanApproximation

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

def IsApproxByPowerSpan (w : Valuation Ω ℝ≥0) (F : Subfield Ω) (z : Ω) (N : ℕ) (x : Ω) (s : ℝ≥0) : Prop :=
  ∃ v, InSpan F (fun i => z ^ i) N v ∧ w (x - v) ≤ s

variable {F : Subfield Ω} {z : Ω} {N : ℕ}

lemma isApproxByPowerSpan_of_valuation_le {x : Ω} {s : ℝ≥0} (h : w x ≤ s) : IsApproxByPowerSpan w F z N x s := ⟨0, inSpan_zero N, by rwa [sub_zero]⟩

lemma isApproxByPowerSpan_mono {x : Ω} {s s' : ℝ≥0} (h : IsApproxByPowerSpan w F z N x s) (hs : s ≤ s') : IsApproxByPowerSpan w F z N x s' := by
  obtain ⟨v, hv, hle⟩ := h
  exact ⟨v, hv, hle.trans hs⟩

lemma isApproxByPowerSpan_add {x y : Ω} {s : ℝ≥0} (hx : IsApproxByPowerSpan w F z N x s) (hy : IsApproxByPowerSpan w F z N y s) : IsApproxByPowerSpan w F z N (x + y) s := by
  obtain ⟨v, hv, h1⟩ := hx
  obtain ⟨v', hv', h2⟩ := hy
  refine ⟨v + v', inSpan_add hv hv', ?_⟩
  have heq : x + y - (v + v') = (x - v) + (y - v') := by ring
  rw [heq]; exact (Valuation.map_add _ _ _).trans (max_le h1 h2)

lemma isApproxByPowerSpan_sub {x y : Ω} {s : ℝ≥0} (hx : IsApproxByPowerSpan w F z N x s) (hy : IsApproxByPowerSpan w F z N y s) : IsApproxByPowerSpan w F z N (x - y) s := by
  obtain ⟨v, hv, h1⟩ := hx
  obtain ⟨v', hv', h2⟩ := hy
  refine ⟨v - v', inSpan_sub hv hv', ?_⟩
  have heq : x - y - (v - v') = (x - v) - (y - v') := by ring
  rw [heq]; exact (Valuation.map_sub _ _ _).trans (max_le h1 h2)

lemma isApproxByPowerSpan_const_mul {c x : Ω} {s : ℝ≥0} (hc : c ∈ F) (hx : IsApproxByPowerSpan w F z N x s) : IsApproxByPowerSpan w F z N (c * x) (w c * s) := by
  obtain ⟨v, hv, h1⟩ := hx
  refine ⟨c * v, inSpan_mul hc hv, ?_⟩
  rw [← mul_sub, map_mul]; gcongr

lemma isApproxByPowerSpan_sum {ι : Type*} (S : Finset ι) (f : ι → Ω) {s : ℝ≥0} (h : ∀ i ∈ S, IsApproxByPowerSpan w F z N (f i) s) :
    IsApproxByPowerSpan w F z N (∑ i ∈ S, f i) s := by
  classical
  induction S using Finset.induction_on with
  | empty => exact isApproxByPowerSpan_of_valuation_le (by simp)
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact isApproxByPowerSpan_add (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem isApproxByPowerSpan_pow_add_of_contraction (hr : 0 < w z) (hr1 : w z < 1) (Ψ : ℕ → Ω) (hΨF : ∀ j, Ψ j ∈ F)
    (hsum : ValuationHasSum w (fun j => Ψ j * z ^ j) 0)
    (hN0 : Ψ N ≠ 0) (hNle : ∀ j, w (Ψ j) * w z ^ j ≤ w (Ψ N) * w z ^ N)
    {b : ℝ≥0} (hb0 : 0 < b) (hbj : ∀ j, N < j → w (Ψ j) * w z ^ j ≤ b)
    {t : ℝ≥0} (ht : 0 < t) (hP : ∀ j, N ≤ j → IsApproxByPowerSpan w F z N (z ^ j) (t * w z ^ j)) :
    ∀ m, IsApproxByPowerSpan w F z N (z ^ (N + m)) (b / (w (Ψ N) * w z ^ N) * t * w z ^ (N + m)) := by
  have hw0 : w (Ψ N) ≠ 0 := ((Valuation.pos_iff w).2 hN0).ne'
  have hr0 : w z ≠ 0 := hr.ne'
  have hc0 : 0 < w (Ψ N) * w z ^ N := mul_pos ((Valuation.pos_iff w).2 hN0) (pow_pos hr N)
  unfold ValuationHasSum at hsum
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  have hT : 0 < b * t * w z ^ m := by positivity
  obtain ⟨M0, hM0⟩ := hsum (b * t * w z ^ m) hT
  have hMemRange : N ∈ Finset.range (max M0 (N + 1)) :=
    Finset.mem_range.2 (lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_right _ _))
  have hfull : w (∑ j ∈ Finset.range (max M0 (N + 1)), Ψ j * z ^ (j + m)) ≤ b * t * w z ^ m := by
    have heq : ∑ j ∈ Finset.range (max M0 (N + 1)), Ψ j * z ^ (j + m) =
        z ^ m * ∑ j ∈ Finset.range (max M0 (N + 1)), Ψ j * z ^ j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
    have h1 := hM0 (max M0 (N + 1)) (le_max_left _ _)
    rw [zero_sub, Valuation.map_neg] at h1
    rw [heq, map_mul, map_pow]
    calc w z ^ m * w (∑ j ∈ Finset.range (max M0 (N + 1)), Ψ j * z ^ j)
        ≤ 1 * w (∑ j ∈ Finset.range (max M0 (N + 1)), Ψ j * z ^ j) :=
          by gcongr; exact pow_le_one₀ zero_le hr1.le
      _ ≤ b * t * w z ^ m := by rw [one_mul]; exact h1.le
  have hsplit := Finset.add_sum_erase (Finset.range (max M0 (N + 1))) (fun j => Ψ j * z ^ (j + m)) hMemRange
  have hrest : IsApproxByPowerSpan w F z N (∑ j ∈ (Finset.range (max M0 (N + 1))).erase N, Ψ j * z ^ (j + m))
      (b * t * w z ^ m) := by
    apply isApproxByPowerSpan_sum
    intro j hj
    have hjN := Finset.ne_of_mem_erase hj
    rcases lt_or_gt_of_ne hjN with hlt | hgt
    · by_cases hjm : j + m < N
      · have h0 : IsApproxByPowerSpan w F z N (z ^ (j + m)) 0 := ⟨z ^ (j + m), inSpan_basis_of_lt hjm, by simp⟩
        exact isApproxByPowerSpan_mono (isApproxByPowerSpan_const_mul (hΨF j) h0) (by rw [mul_zero]; exact zero_le)
      · have hm' : j + m - N < m := by omega
        have h1 := ih (j + m - N) hm'
        have hidx : N + (j + m - N) = j + m := by omega
        rw [hidx] at h1
        refine isApproxByPowerSpan_mono (isApproxByPowerSpan_const_mul (hΨF j) h1) ?_
        have e1 : w (Ψ j) * (b / (w (Ψ N) * w z ^ N) * t * w z ^ (j + m)) =
            (w (Ψ j) * w z ^ j) * (b / (w (Ψ N) * w z ^ N) * t * w z ^ m) := by rw [pow_add]; ring
        rw [e1]
        calc (w (Ψ j) * w z ^ j) * (b / (w (Ψ N) * w z ^ N) * t * w z ^ m)
            ≤ (w (Ψ N) * w z ^ N) * (b / (w (Ψ N) * w z ^ N) * t * w z ^ m) :=
              mul_le_mul_of_nonneg_right (hNle j) zero_le
          _ = b * t * w z ^ m := by field_simp
    · have h1 := hP (j + m) (by omega)
      refine isApproxByPowerSpan_mono (isApproxByPowerSpan_const_mul (hΨF j) h1) ?_
      have e1 : w (Ψ j) * (t * w z ^ (j + m)) = (w (Ψ j) * w z ^ j) * (t * w z ^ m) := by
        rw [pow_add]; ring
      rw [e1, mul_assoc b]
      gcongr; exact hbj j hgt
  have hApproxByPowerSpan : IsApproxByPowerSpan w F z N (Ψ N * z ^ (N + m)) (b * t * w z ^ m) := by
    have : Ψ N * z ^ (N + m) = (∑ j ∈ Finset.range (max M0 (N + 1)), Ψ j * z ^ (j + m)) -
        ∑ j ∈ (Finset.range (max M0 (N + 1))).erase N, Ψ j * z ^ (j + m) := by
      rw [← hsplit]; ring
    rw [this]; exact isApproxByPowerSpan_sub (isApproxByPowerSpan_of_valuation_le hfull) hrest
  have h2 := isApproxByPowerSpan_const_mul (F.inv_mem (hΨF N)) hApproxByPowerSpan
  rw [← mul_assoc, inv_mul_cancel₀ hN0, one_mul] at h2
  refine isApproxByPowerSpan_mono h2 (le_of_eq ?_)
  rw [map_inv₀, pow_add]
  field_simp

end PowerSpanApproximation

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PowerSpanApproximation in
theorem isIntegral_closureSubfield_of_valuationHasSum_zero {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (hc : ThickLocalUniformization.IsCompleteValuation w)
    {κ : Subfield Ω} (l : IntermediateField κ Ω) (Ψ : ℕ → Ω)
    (hΨ : ∀ j, Ψ j ∈ closureSubfield w (l : Set Ω) ∧ w (Ψ j) ≤ 1) (hne : ∃ j, Ψ j ≠ 0) (z : Ω) (hz : w z < 1)
    (hsum : ValuationHasSum w (fun j => Ψ j * z ^ j) 0) : IsIntegral (closureSubfield w (l : Set Ω)) z := by
  by_cases hz0 : z = 0
  · rw [hz0]; exact isIntegral_zero
  have hr : 0 < w z := (Valuation.pos_iff w).2 hz0
  have ht0 : ∀ ε : ℝ≥0, 0 < ε → ∃ J, ∀ j, J ≤ j → w (Ψ j) * w z ^ j < ε := by
    intro ε hε
    obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one hε hz
    refine ⟨J, fun j hj => lt_of_le_of_lt ?_ hJ⟩
    calc w (Ψ j) * w z ^ j ≤ 1 * w z ^ j := mul_le_mul_of_nonneg_right (hΨ j).2 zero_le
      _ ≤ w z ^ J := by rw [one_mul]; exact pow_le_pow_of_le_one zero_le hz.le hj
  obtain ⟨N, hN0, hNle, hNlt, hNt⟩ := StrassmannPreparation.exists_isStrassmannIndex (w := w) Ψ hr hne ht0
  have hc0 : 0 < w (Ψ N) * w z ^ N := mul_pos ((Valuation.pos_iff w).2 hN0) (pow_pos hr N)
  obtain ⟨b, hb0, hbc, hbj⟩ : ∃ b : ℝ≥0, 0 < b ∧ b < w (Ψ N) * w z ^ N ∧
      ∀ j, N < j → w (Ψ j) * w z ^ j ≤ b := by
    obtain ⟨J, hJ⟩ := hNt ((w (Ψ N) * w z ^ N) / 2) (by positivity)
    have hS : (Finset.Ioo N J).sup (fun j => w (Ψ j) * w z ^ j) < w (Ψ N) * w z ^ N :=
      (Finset.sup_lt_iff (lt_of_le_of_lt bot_le hc0)).2 (fun j hj => hNlt j (Finset.mem_Ioo.1 hj).1)
    refine ⟨max ((Finset.Ioo N J).sup (fun j => w (Ψ j) * w z ^ j)) ((w (Ψ N) * w z ^ N) / 2),
      lt_of_lt_of_le (by positivity) (le_max_right _ _), max_lt hS (half_lt_self hc0), fun j hj => ?_⟩
    by_cases hjJ : j < J
    · exact le_trans (Finset.le_sup (f := fun j => w (Ψ j) * w z ^ j) (Finset.mem_Ioo.2 ⟨hj, hjJ⟩))
        (le_max_left _ _)
    · exact le_trans (hJ j (not_lt.1 hjJ)).le (le_max_right _ _)
  have hΨF : ∀ j, Ψ j ∈ closureSubfield w (l : Set Ω) := fun j => (hΨ j).1
  have hθ1 : b / (w (Ψ N) * w z ^ N) < 1 := (div_lt_one hc0).2 hbc
  have hθ0 : 0 < b / (w (Ψ N) * w z ^ N) := div_pos hb0 hc0
  have hPk : ∀ k : ℕ, ∀ j, N ≤ j →
      IsApproxByPowerSpan w (closureSubfield w (l : Set Ω)) z N (z ^ j) ((b / (w (Ψ N) * w z ^ N)) ^ k * w z ^ j) := by
    intro k
    induction k with
    | zero => intro j _; exact isApproxByPowerSpan_of_valuation_le (by rw [pow_zero, one_mul, map_pow])
    | succ k ih =>
      intro j hj
      have h1 := isApproxByPowerSpan_pow_add_of_contraction hr hz Ψ hΨF hsum hN0 hNle hb0 hbj (pow_pos hθ0 k) ih (j - N)
      rw [Nat.add_sub_cancel' hj] at h1
      rw [pow_succ']; exact h1
  have happ : ∀ ε : ℝ≥0, 0 < ε →
      ∃ v, InSpan (closureSubfield w (l : Set Ω)) (fun i => z ^ i) N v ∧ w (z ^ N - v) < ε := by
    intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hθ1
    obtain ⟨v, hv, hle⟩ := hPk k N le_rfl
    refine ⟨v, hv, lt_of_le_of_lt (hle.trans ?_) hk⟩
    calc (b / (w (Ψ N) * w z ^ N)) ^ k * w z ^ N ≤ (b / (w (Ψ N) * w z ^ N)) ^ k * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ zero_le hz.le) zero_le
      _ = _ := mul_one _
  obtain ⟨a, ha, heq⟩ := inSpan_of_forall_approx (exists_tendsto_of_cauchy_mem_closureSubfield hc l) N (z ^ N) happ
  cases N with
  | zero => simp at heq
  | succ n =>
    refine ⟨X ^ (n + 1) - ∑ i ∈ Finset.range (n + 1), C (⟨a i, ha i⟩ : closureSubfield w (l : Set Ω)) * X ^ i, ?_, ?_⟩
    · apply Polynomial.monic_X_pow_sub
      refine (Polynomial.degree_sum_le _ _).trans_lt
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi => ?_)
      exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (by exact_mod_cast Finset.mem_range.1 hi)
    · simp only [eval₂_sub, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C]
      rw [sub_eq_zero, heq]
      rfl

theorem zerosIntegralOverCompletion_of_prime (p : ℕ) [Fact p.Prime] : ZerosIntegralOverCompletion.{u} p := by
  intro Ω _ _ _ w hc κ l Ψ hΨ hne z hz hsum
  exact isIntegral_closureSubfield_of_valuationHasSum_zero w hc l Ψ hΨ hne z hz hsum

theorem zeros_isAlgebraic : ZerosAreAlgebraic.{u} := by
  intro Ω _ _ w hc κ l Ψ z hΨF hΨ1 hne hz hZ
  have h0 := hZ 0 Nat.one_pos
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero] at h0
  exact isIntegral_closureSubfield_of_valuationHasSum_zero w hc l Ψ (fun j => ⟨hΨF j, hΨ1 j⟩) hne z hz h0

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
