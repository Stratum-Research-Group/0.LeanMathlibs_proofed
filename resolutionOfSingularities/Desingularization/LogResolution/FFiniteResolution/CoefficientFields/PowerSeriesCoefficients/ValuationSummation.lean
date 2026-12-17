import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChartSteps
open scoped NNReal
open Finset

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace ValuationSummation

variable {Ω : Type*} [Field Ω] (w : Valuation Ω ℝ≥0)

lemma eq_zero_of_forall_pos_valuation_lt {x : Ω} (h : ∀ ε : ℝ≥0, 0 < ε → w x < ε) : x = 0 := by
  by_contra hx
  have hpos : 0 < w x := by
    rw [pos_iff_ne_zero, Ne, Valuation.zero_iff]; exact hx
  exact lt_irrefl _ (h _ hpos)

lemma valuationHasSum_unique {a : ℕ → Ω} {s t : Ω} (hs : ValuationHasSum w a s) (ht : ValuationHasSum w a t) : s = t := by
  rw [← sub_eq_zero]
  apply eq_zero_of_forall_pos_valuation_lt w
  intro ε hε
  obtain ⟨N₁, h₁⟩ := hs ε hε
  obtain ⟨N₂, h₂⟩ := ht ε hε
  have e : s - t = (s - ∑ j ∈ range (max N₁ N₂), a j) - (t - ∑ j ∈ range (max N₁ N₂), a j) := by ring
  rw [e]
  exact lt_of_le_of_lt (w.map_sub _ _) (max_lt (h₁ _ (le_max_left _ _)) (h₂ _ (le_max_right _ _)))

lemma valuationHasSum_add {a b : ℕ → Ω} {s t : Ω} (hs : ValuationHasSum w a s) (ht : ValuationHasSum w b t) :
    ValuationHasSum w (fun j => a j + b j) (s + t) := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := hs ε hε
  obtain ⟨N₂, h₂⟩ := ht ε hε
  refine ⟨max N₁ N₂, fun M hM => ?_⟩
  have e : s + t - ∑ j ∈ range M, (a j + b j) =
      (s - ∑ j ∈ range M, a j) + (t - ∑ j ∈ range M, b j) := by
    rw [Finset.sum_add_distrib]; ring
  rw [e]
  exact lt_of_le_of_lt (w.map_add _ _)
    (max_lt (h₁ M (le_of_max_le_left hM)) (h₂ M (le_of_max_le_right hM)))

lemma valuationHasSum_sub {a b : ℕ → Ω} {s t : Ω} (hs : ValuationHasSum w a s) (ht : ValuationHasSum w b t) :
    ValuationHasSum w (fun j => a j - b j) (s - t) := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := hs ε hε
  obtain ⟨N₂, h₂⟩ := ht ε hε
  refine ⟨max N₁ N₂, fun M hM => ?_⟩
  have e : s - t - ∑ j ∈ range M, (a j - b j) =
      (s - ∑ j ∈ range M, a j) - (t - ∑ j ∈ range M, b j) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [e]
  exact lt_of_le_of_lt (w.map_sub _ _)
    (max_lt (h₁ M (le_of_max_le_left hM)) (h₂ M (le_of_max_le_right hM)))

lemma valuation_le_of_valuationHasSum {a : ℕ → Ω} {s : Ω} (hs : ValuationHasSum w a s) {c : ℝ≥0} (hc : ∀ i, w (a i) ≤ c) : w s ≤ c := by
  by_contra hlt
  rw [not_le] at hlt
  have hpos : 0 < w s := lt_of_le_of_lt zero_le hlt
  obtain ⟨N, hN⟩ := hs (w s) hpos
  have h1 := hN N le_rfl
  have h2 : w (∑ j ∈ range N, a j) ≤ c := w.map_sum_le (fun i _ => hc i)
  have h3 : w ((s - ∑ j ∈ range N, a j) + ∑ j ∈ range N, a j) < w s :=
    lt_of_le_of_lt (w.map_add _ _) (max_lt h1 (lt_of_le_of_lt h2 hlt))
  rw [sub_add_cancel] at h3
  exact lt_irrefl _ h3

lemma valuation_sum_range_sub_le_pow {b : ℕ → Ω} {r : ℝ≥0} (hr : r ≤ 1) (hb : ∀ k, w (b k) ≤ r ^ k) {n m : ℕ} (hnm : n ≤ m) :
    w (∑ j ∈ range m, b j - ∑ j ∈ range n, b j) ≤ r ^ n := by
  rw [← Finset.sum_Ico_eq_sub _ hnm]
  apply w.map_sum_le
  intro k hk
  exact le_trans (hb k) (pow_le_pow_of_le_one zero_le hr (Finset.mem_Ico.1 hk).1)

lemma valuation_sum_range_le_one_of_le_pow {b : ℕ → Ω} {r : ℝ≥0} (hr : r ≤ 1) (hb : ∀ k, w (b k) ≤ r ^ k) (m : ℕ) :
    w (∑ j ∈ range m, b j) ≤ 1 :=
  w.map_sum_le (fun k _ => le_trans (hb k) (pow_le_one₀ zero_le hr))

lemma exists_valuationHasSum_of_le_geometric (hc : ThickLocalUniformization.IsCompleteValuation w) {b : ℕ → Ω} {r : ℝ≥0} (hr : r < 1) (hb : ∀ k, w (b k) ≤ r ^ k) :
    ∃ s, ValuationHasSum w b s := by
  obtain ⟨y, hy⟩ := hc (fun n => ∑ j ∈ range n, b j) (by
    intro ε hε
    obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one hε hr
    refine ⟨N, fun m hm n hn => ?_⟩
    rcases le_total n m with h | h
    · exact lt_of_le_of_lt (le_trans (valuation_sum_range_sub_le_pow w hr.le hb h) (pow_le_pow_of_le_one zero_le hr.le hn)) hN
    · rw [Valuation.map_sub_swap]
      exact lt_of_le_of_lt (le_trans (valuation_sum_range_sub_le_pow w hr.le hb h) (pow_le_pow_of_le_one zero_le hr.le hm)) hN)
  refine ⟨y, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hy ε hε
  exact ⟨N, fun M hM => by rw [Valuation.map_sub_swap]; exact hN M hM⟩

lemma valuationHasSum_cauchyProduct_mul {a b : ℕ → Ω} {A B : Ω} {r : ℝ≥0} (hr : r < 1) (ha : ∀ k, w (a k) ≤ r ^ k)
    (hb : ∀ k, w (b k) ≤ r ^ k) (hA : ValuationHasSum w a A) (hB : ValuationHasSum w b B) :
    ValuationHasSum w (fun j => ∑ i ∈ range (j + 1), a i * b (j - i)) (A * B) := by
  intro ε hε
  have hε1 : 0 < min ε 1 := lt_min hε one_pos
  obtain ⟨N₁, h₁⟩ := hA _ hε1
  obtain ⟨N₂, h₂⟩ := hB _ hε1
  obtain ⟨N₃, h₃⟩ := NNReal.exists_pow_lt_of_lt_one hε hr
  refine ⟨max (max N₁ N₂) N₃, fun M hM => ?_⟩
  have hM1 : N₁ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have hM2 : N₂ ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
  have hM3 : N₃ ≤ M := le_trans (le_max_right _ _) hM
  have hdiag : ∑ j ∈ range M, ∑ i ∈ range (j + 1), a i * b (j - i) =
      ∑ i ∈ range M, a i * ∑ k ∈ range (M - i), b k := by
    have hf := Finset.sum_range_diag_flip M (fun i k => a i * b k)
    rw [hf]
    exact Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
  have e2 : ∑ i ∈ range M, a i * (∑ k ∈ range M, b k - ∑ k ∈ range (M - i), b k) =
      (∑ i ∈ range M, a i) * (∑ k ∈ range M, b k) - ∑ i ∈ range M, a i * ∑ k ∈ range (M - i), b k := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have e : A * B - ∑ j ∈ range M, ∑ i ∈ range (j + 1), a i * b (j - i) =
      (((A - ∑ i ∈ range M, a i) * (B - ∑ k ∈ range M, b k) +
        (∑ i ∈ range M, a i) * (B - ∑ k ∈ range M, b k)) +
        (A - ∑ i ∈ range M, a i) * (∑ k ∈ range M, b k)) +
      ∑ i ∈ range M, a i * (∑ k ∈ range M, b k - ∑ k ∈ range (M - i), b k) := by
    rw [hdiag, e2]; ring
  rw [e]
  have hA1 := h₁ M hM1
  have hB1 := h₂ M hM2
  have hAle : w (A - ∑ i ∈ range M, a i) < ε := lt_of_lt_of_le hA1 (min_le_left _ _)
  have hBle : w (B - ∑ k ∈ range M, b k) < ε := lt_of_lt_of_le hB1 (min_le_left _ _)
  have hB1' : w (B - ∑ k ∈ range M, b k) ≤ 1 := le_trans hB1.le (min_le_right _ _)
  have hpA := valuation_sum_range_le_one_of_le_pow w hr.le ha M
  have hpB := valuation_sum_range_le_one_of_le_pow w hr.le hb M
  have t1 : w ((A - ∑ i ∈ range M, a i) * (B - ∑ k ∈ range M, b k)) < ε := by
    rw [w.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hB1') hAle
  have t2 : w ((∑ i ∈ range M, a i) * (B - ∑ k ∈ range M, b k)) < ε := by
    rw [w.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hpA) hBle
  have t3 : w ((A - ∑ i ∈ range M, a i) * (∑ k ∈ range M, b k)) < ε := by
    rw [w.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hpB) hAle
  have t4 : w (∑ i ∈ range M, a i * (∑ k ∈ range M, b k - ∑ k ∈ range (M - i), b k)) < ε := by
    refine lt_of_le_of_lt ?_ (lt_of_le_of_lt (pow_le_pow_of_le_one zero_le hr.le hM3) h₃)
    apply w.map_sum_le
    intro i hi
    have hiM : i ≤ M := (Finset.mem_range.1 hi).le
    rw [w.map_mul]
    calc w (a i) * w (∑ k ∈ range M, b k - ∑ k ∈ range (M - i), b k) ≤ r ^ i * r ^ (M - i) :=
          mul_le_mul' (ha i) (valuation_sum_range_sub_le_pow w hr.le hb (Nat.sub_le M i))
      _ = r ^ M := by rw [← pow_add, Nat.add_sub_cancel' hiM]
  exact lt_of_le_of_lt (w.map_add _ _) (max_lt (lt_of_le_of_lt (w.map_add _ _)
    (max_lt (lt_of_le_of_lt (w.map_add _ _) (max_lt t1 t2)) t3)) t4)

end ValuationSummation

variable (p : ℕ) [Fact p.Prime]

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ValuationSummation in
theorem existsTwistedRingHom : ExistsTwistedRingHom.{u} p := by
  intro Ω _ _ w hc κ l S wc wlog DD hH hpres δ hδ
  obtain ⟨h0, hlb, -⟩ := hH
  have hle1 : ∀ g ∈ S.ambientSubring, w g ≤ 1 := by
    intro g hg
    obtain ⟨x, hx, rfl⟩ := (Subalgebra.mem_map).1 ((Subalgebra.mem_toSubring).1 hg)
    obtain ⟨_, _, _, hle, _⟩ := S.regm
    exact hle ⟨x, hx⟩
  have hhat : ∀ g ∈ S.ambientSubring, g ∈ adicCompletion w S.ambientSubring := fun g hg =>
    ⟨fun _ => ⟨g, hg⟩, fun N => by simp, fun ε hε => ⟨0, fun N _ => by simpa using hε⟩⟩
  have hterm : ∀ g ∈ S.ambientSubring, ∀ i, w (DD i g * δ ^ i) ≤ (w δ) ^ i := by
    intro g hg i
    rw [w.map_mul, w.map_pow]
    exact mul_le_of_le_one_left zero_le (hle1 _ (hpres i g hg))
  have hex : ∀ g : S.ambientSubring, ∃ s, ValuationHasSum w (fun i => DD i (g : Ω) * δ ^ i) s :=
    fun g => exists_valuationHasSum_of_le_geometric (b := fun i => DD i (g : Ω) * δ ^ i) (r := w δ) w hc hδ (hterm g g.2)
  choose σf hσ using hex
  have hadd : ∀ f g : S.ambientSubring, σf (f + g) = σf f + σf g := by
    intro f g
    have e : (fun i => DD i ((f + g : S.ambientSubring) : Ω) * δ ^ i) =
        fun i => DD i (f : Ω) * δ ^ i + DD i (g : Ω) * δ ^ i := by
      funext i
      rw [Subring.coe_add, (hlb i _ (hhat _ f.2) _ (hhat _ g.2)).1, add_mul]
    have h := hσ (f + g)
    rw [e] at h
    exact valuationHasSum_unique w h (valuationHasSum_add w (hσ f) (hσ g))
  have hmul : ∀ f g : S.ambientSubring, σf (f * g) = σf f * σf g := by
    intro f g
    have e : (fun i => DD i ((f * g : S.ambientSubring) : Ω) * δ ^ i) =
        fun j => ∑ i ∈ range (j + 1), (DD i (f : Ω) * δ ^ i) * (DD (j - i) (g : Ω) * δ ^ (j - i)) := by
      funext j
      rw [Subring.coe_mul, (hlb j _ (hhat _ f.2) _ (hhat _ g.2)).2, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hp : δ ^ j = δ ^ i * δ ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' hij]
      rw [hp]; ring
    have h := hσ (f * g)
    rw [e] at h
    exact valuationHasSum_unique w h (valuationHasSum_cauchyProduct_mul (a := fun i => DD i (f : Ω) * δ ^ i)
      (b := fun i => DD i (g : Ω) * δ ^ i) (r := w δ) w hδ (hterm f f.2) (hterm g g.2) (hσ f) (hσ g))
  have hsub : ∀ g : S.ambientSubring, w (σf g - g) ≤ w δ := by
    intro g
    have hg0 : ValuationHasSum w (fun i => if i = 0 then (g : Ω) else 0) g := by
      intro ε hε
      refine ⟨1, fun M hM => ?_⟩
      have h0M : 0 ∈ range M := Finset.mem_range.2 (by omega)
      rw [Finset.sum_ite_eq' (range M) 0 (fun _ => (g : Ω)), if_pos h0M, sub_self, map_zero]
      exact hε
    refine valuation_le_of_valuationHasSum w (valuationHasSum_sub w (hσ g) hg0) (fun i => ?_)
    by_cases hi : i = 0
    · subst hi
      simp only [if_true, pow_zero, mul_one]
      rw [h0 _ (hhat _ g.2), sub_self, map_zero]
      exact zero_le
    · rw [if_neg hi, sub_zero]
      exact le_trans (hterm g g.2 i) (pow_le_of_le_one zero_le hδ.le hi)
  have hzero : σf 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    linear_combination -h
  have hone : σf 1 = 1 := by
    have h := hmul 1 1
    rw [mul_one] at h
    have hne : σf 1 ≠ 0 := by
      intro h'
      have h2 := hsub 1
      rw [h', zero_sub, Valuation.map_neg, Subring.coe_one, map_one] at h2
      exact absurd hδ (not_lt.2 h2)
    exact mul_left_cancel₀ hne (by rw [mul_one]; exact h.symm)
  exact ⟨{ toFun := σf, map_one' := hone, map_mul' := hmul, map_zero' := hzero, map_add' := hadd },
    fun g => hσ g, fun g => hsub g⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
