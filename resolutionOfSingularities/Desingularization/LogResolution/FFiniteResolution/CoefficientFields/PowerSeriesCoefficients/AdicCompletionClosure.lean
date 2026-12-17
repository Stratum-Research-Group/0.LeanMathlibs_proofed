import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.FrobeniusApproximation
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ClosedBallIdeal
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionSeries

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosedBallIdeal

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (R : Subring Ω)

private theorem mem_adicCompletion_of_mem {a : Ω} (ha : a ∈ R) : a ∈ adicCompletion w R := by
  refine ⟨fun _ => ⟨a, ha⟩, fun N => by simp, fun ε hε => ⟨0, fun N _ => by simpa using hε⟩⟩

private theorem add_mem_adicCompletion {f g : Ω} (hf : f ∈ adicCompletion w R) (hg : g ∈ adicCompletion w R) : f + g ∈ adicCompletion w R := by
  obtain ⟨r, hr, hrl⟩ := hf
  obtain ⟨s, hs, hsl⟩ := hg
  refine ⟨fun N => r N + s N, fun N => ?_, fun ε hε => ?_⟩
  · have : r (N + 1) + s (N + 1) - (r N + s N) = (r (N + 1) - r N) + (s (N + 1) - s N) := by ring
    rw [this]; exact Ideal.add_mem _ (hr N) (hs N)
  · obtain ⟨N1, h1⟩ := hrl ε hε
    obtain ⟨N2, h2⟩ := hsl ε hε
    refine ⟨max N1 N2, fun N hN => ?_⟩
    have e : f + g - ((r N + s N : R) : Ω) = (f - r N) + (g - s N) := by push_cast; ring
    rw [e]
    exact w.map_add_lt (h1 N (le_of_max_le_left hN)) (h2 N (le_of_max_le_right hN))

variable (hw : ∀ x : R, w (x : Ω) ≤ 1)
include hw

private theorem valuation_le_one_of_mem_adicCompletion {f : Ω} (hf : f ∈ adicCompletion w R) : w f ≤ 1 := by
  obtain ⟨r, _, hrl⟩ := hf
  obtain ⟨N, hN⟩ := hrl 1 one_pos
  have e : f = (f - r N) + r N := by ring
  rw [e]
  exact (w.map_add _ _).trans (max_le (hN N le_rfl).le (hw _))

private theorem mul_mem_adicCompletion {f g : Ω} (hf : f ∈ adicCompletion w R) (hg : g ∈ adicCompletion w R) : f * g ∈ adicCompletion w R := by
  have hf1 := valuation_le_one_of_mem_adicCompletion w R hw hf
  obtain ⟨r, hr, hrl⟩ := hf
  obtain ⟨s, hs, hsl⟩ := hg
  refine ⟨fun N => r N * s N, fun N => ?_, fun ε hε => ?_⟩
  · have : r (N + 1) * s (N + 1) - r N * s N =
        r (N + 1) * (s (N + 1) - s N) + (r (N + 1) - r N) * s N := by ring
    rw [this]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hs N)) (Ideal.mul_mem_right _ _ (hr N))
  · obtain ⟨N1, h1⟩ := hrl ε hε
    obtain ⟨N2, h2⟩ := hsl ε hε
    refine ⟨max N1 N2, fun N hN => ?_⟩
    have e : f * g - ((r N * s N : R) : Ω) = f * (g - s N) + (f - r N) * s N := by push_cast; ring
    rw [e]
    refine w.map_add_lt ?_ ?_
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le hf1).trans_lt (h2 N (le_of_max_le_right hN))
    · rw [map_mul]
      exact (mul_le_of_le_one_right zero_le (hw _)).trans_lt (h1 N (le_of_max_le_left hN))

private theorem pow_le_closedBallIdeal_pow {J : Ideal R} {c : ℝ≥0}
    (hJ : J ≤ closedBallIdeal w R hw c) : ∀ n, J ^ n ≤ closedBallIdeal w R hw (c ^ n) := by
  intro n
  induction n with
  | zero => intro x _; rw [mem_closedBallIdeal, pow_zero]; exact hw x
  | succ n ih =>
    rw [pow_succ, Ideal.mul_le]
    intro a ha b hb
    rw [mem_closedBallIdeal]
    show w ((a : Ω) * b) ≤ c ^ (n + 1)
    rw [map_mul, pow_succ]
    exact mul_le_mul' (ih ha) (hJ hb)

private theorem valuation_sub_le_pow_of_adic_approx {c : ℝ≥0} (hI : spanValuationLtOne w R ≤ closedBallIdeal w R hw c) {h : Ω} {s : ℕ → R}
    (hs : ∀ N, s (N + 1) - s N ∈ spanValuationLtOne w R ^ N)
    (hl : ∀ ε : ℝ≥0, 0 < ε → ∃ N₀, ∀ N, N₀ ≤ N → w (h - s N) < ε) (N : ℕ) :
    w (h - s N) ≤ c ^ N := by
  by_contra hlt
  push Not at hlt
  obtain ⟨N₀, hN₀⟩ := hl (w (h - s N)) (lt_of_le_of_lt zero_le hlt)
  have h1 := hN₀ (max N₀ N) (le_max_left _ _)
  have h2 : w (((s (max N₀ N) - s N : R)) : Ω) ≤ c ^ N :=
    pow_le_closedBallIdeal_pow w R hw hI N (sub_mem_pow_of_succ_sub_mem_pow hs N _ (le_max_right _ _))
  push_cast at h2
  have e : h - s N = (h - s (max N₀ N)) + ((s (max N₀ N) : Ω) - s N) := by ring
  have h3 := w.map_add (h - s (max N₀ N)) ((s (max N₀ N) : Ω) - s N)
  rw [← e] at h3
  exact lt_irrefl _ (h3.trans_lt (max_lt h1 (h2.trans_lt hlt)))

theorem series_mem_adicCompletion {c : ℝ≥0} (hc : c < 1) (hI : spanValuationLtOne w R ≤ closedBallIdeal w R hw c) (μ : R) (hμ : μ ∈ spanValuationLtOne w R)
    (e : ℕ → Ω) (he : ∀ k, e k ∈ adicCompletion w R) (F : Ω)
    (hF : ∀ ε : ℝ≥0, 0 < ε → ∃ N₀, ∀ N, N₀ ≤ N →
      w (F - ∑ k ∈ Finset.range N, (μ : Ω) ^ k * e k) < ε) :
    F ∈ adicCompletion w R := by
  choose s hs hsl using he
  refine ⟨fun N => ∑ k ∈ Finset.range N, μ ^ k * s k N, fun N => ?_, fun ε hε => ?_⟩
  · have : ∑ k ∈ Finset.range (N + 1), μ ^ k * s k (N + 1) - ∑ k ∈ Finset.range N, μ ^ k * s k N
        = μ ^ N * s N (N + 1) + ∑ k ∈ Finset.range N, μ ^ k * (s k (N + 1) - s k N) := by
      rw [Finset.sum_range_succ]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hμ N))
      (Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hs k N))
  · obtain ⟨N₁, h1⟩ := exists_pow_lt_of_lt_one hε hc
    obtain ⟨N₂, h2⟩ := hF ε hε
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    have e1 : F - ((∑ k ∈ Finset.range N, μ ^ k * s k N : R) : Ω) =
        (F - ∑ k ∈ Finset.range N, (μ : Ω) ^ k * e k) +
          ∑ k ∈ Finset.range N, (μ : Ω) ^ k * (e k - s k N) := by
      push_cast
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [e1]
    refine w.map_add_lt (h2 N (le_of_max_le_right hN)) ?_
    have hb : w (∑ k ∈ Finset.range N, (μ : Ω) ^ k * (e k - s k N)) ≤ c ^ N := by
      refine w.map_sum_le fun k _ => ?_
      rw [map_mul, map_pow]
      exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (hw μ))).trans
        (valuation_sub_le_pow_of_adic_approx w R hw hI (hs k) (hsl k) N)
    exact hb.trans_lt ((pow_le_pow_right_of_le_one' hc.le (le_of_max_le_left hN)).trans_lt h1)

end

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

private theorem div_pow_mem_adicCompletion_of_mem_pow (R S : Subring Ω) (hwS : ∀ z : S, w (z : Ω) ≤ 1) (μ : Ω)
    (hR : ∀ z : R, (z : Ω) ∈ adicCompletion w S) (hdiv : ∀ f : R, w (f : Ω) < 1 → (f : Ω) / μ ∈ adicCompletion w S) :
    ∀ k, ∀ z ∈ spanValuationLtOne w R ^ k, (z : Ω) / μ ^ k ∈ adicCompletion w S := by
  have h1 : ∀ z ∈ spanValuationLtOne w R, (z : Ω) / μ ∈ adicCompletion w S := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx => exact hdiv x hx
    | zero => simpa using mem_adicCompletion_of_mem w S S.zero_mem
    | add x y _ _ hx hy => rw [Subring.coe_add, add_div]; exact add_mem_adicCompletion w S hx hy
    | smul a x _ hx =>
      show ((a : Ω) * x) / μ ∈ adicCompletion w S
      rw [mul_div_assoc]; exact mul_mem_adicCompletion w S hwS (hR a) hx
  intro k
  induction k with
  | zero => intro z _; rw [pow_zero, div_one]; exact hR z
  | succ k ih =>
    intro z hz
    rw [pow_succ] at hz
    refine Submodule.mul_induction_on hz (fun m hm n hn => ?_) (fun x y hx hy => ?_)
    · rw [Subring.coe_mul, pow_succ, mul_div_mul_comm]; exact mul_mem_adicCompletion w S hwS (ih m hm) (h1 n hn)
    · rw [Subring.coe_add, add_div]; exact add_mem_adicCompletion w S hx hy

theorem adicCompletion_subset_monomialFractionClosure {A : Set Ω} (S R : Subring Ω) {r : ℕ} (x : Fin r → Ω)
    (hwS : ∀ z : S, w (z : Ω) ≤ 1) {c : ℝ≥0} (hc : c < 1) (hI : spanValuationLtOne w S ≤ closedBallIdeal w S hwS c)
    (μS : S) (hμS : (μS : Ω) = ∏ i, x i) (hμI : μS ∈ spanValuationLtOne w S) (hμ0 : (∏ i, x i) ≠ 0)
    (hRSubMonomialClosure : (R : Set Ω) ⊆ monomialFractionClosure w A S x)
    (hdiv : ∀ f : R, w (f : Ω) < 1 → (f : Ω) / ∏ i, x i ∈ adicCompletion w S) :
    adicCompletion w R ⊆ monomialFractionClosure w A S x := by
  intro g hg
  obtain ⟨r, hr, hrl⟩ := hg
  set μ : Ω := ∏ i, x i with hμdef
  have hR : ∀ z : R, (z : Ω) ∈ adicCompletion w S := fun z => (hRSubMonomialClosure z.2).1
  have he : ∀ k, (((r (k + 1) - r k : R)) : Ω) / μ ^ k ∈ adicCompletion w S :=
    fun k => div_pow_mem_adicCompletion_of_mem_pow w R S hwS μ hR hdiv k _ (hr k)
  have hwμ : 0 < w μ := (Valuation.pos_iff w).2 hμ0
  have hF : ∀ j, ((g - r j) / μ ^ j) ∈ adicCompletion w S := by
    intro j
    have hsum : ∀ M, ∑ i ∈ Finset.range M, μ ^ i * ((((r (j + i + 1) - r (j + i) : R)) : Ω) / μ ^ (j + i))
        = ((r (j + M) : Ω) - r j) / μ ^ j := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih, show j + (M + 1) = j + M + 1 from rfl]
        push_cast
        rw [pow_add]
        field_simp
        ring
    refine series_mem_adicCompletion w S hwS hc hI μS hμI (fun i => (((r (j + i + 1) - r (j + i) : R)) : Ω) / μ ^ (j + i))
      (fun i => he (j + i)) _ ?_
    intro ε hε
    have hε' : 0 < ε * w μ ^ j := mul_pos hε (pow_pos hwμ j)
    obtain ⟨N₀, hN₀⟩ := hrl _ hε'
    refine ⟨N₀, fun N hN => ?_⟩
    rw [hμS, hsum N]
    have e2 : (g - r j) / μ ^ j - ((r (j + N) : Ω) - r j) / μ ^ j = (g - r (j + N)) / μ ^ j := by ring
    rw [e2, map_div₀, map_pow, div_lt_iff₀ (pow_pos hwμ j)]
    exact hN₀ (j + N) (hN.trans (Nat.le_add_left _ _))
  refine ⟨?_, fun j => ?_⟩
  · have := add_mem_adicCompletion w S (hF 0) (hR (r 0))
    simpa using this
  · obtain ⟨a, ha, m, hm, hmono, ham, hrest⟩ := (hRSubMonomialClosure (r j).2).2 j
    refine ⟨a, ha, m, hm, hmono, ham, ?_⟩
    have e3 : (g - a / m) / μ ^ j = (g - r j) / μ ^ j + ((r j : Ω) - a / m) / μ ^ j := by ring
    rw [e3]
    exact add_mem_adicCompletion w S (hF j) hrest

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionSeries
