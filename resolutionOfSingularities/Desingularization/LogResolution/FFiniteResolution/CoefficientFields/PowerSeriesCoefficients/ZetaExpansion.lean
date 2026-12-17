import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.StepListRecords
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.WeierstrassPreparationDivision
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialFractionClosure
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.LaurentMonomialsPerronTransform
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialFractions
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.CompletionCoordinateExpansion
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.ZetaExpansion

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem valuation_le_of_mem_span {R : Subring Ω} (hR : ∀ x : R, w (x : Ω) ≤ 1) {m : ℕ} (Z : Fin m → R) {δ : ℝ≥0}
    (hZ : ∀ k, w (Z k : Ω) ≤ δ) {x : R} (hx : x ∈ Ideal.span (Set.range Z)) : w (x : Ω) ≤ δ := by
  obtain ⟨c, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hx
  push_cast
  refine w.map_sum_le fun k _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le (hR _)).trans (hZ k)

theorem valuation_le_pow_of_mem_span_pow {R : Subring Ω} (hR : ∀ x : R, w (x : Ω) ≤ 1) {m : ℕ} (Z : Fin m → R) {δ : ℝ≥0}
    (hZ : ∀ k, w (Z k : Ω) ≤ δ) (n : ℕ) {x : R} (hx : x ∈ Ideal.span (Set.range Z) ^ n) :
    w (x : Ω) ≤ δ ^ n := by
  induction n generalizing x with
  | zero => simpa using hR x
  | succ n ih =>
    rw [pow_succ'] at hx
    refine Submodule.mul_induction_on (C := fun x : R => w (x : Ω) ≤ δ ^ (n + 1)) hx ?_ ?_
    · intro a ha g hg
      rw [Subring.coe_mul, map_mul, pow_succ']
      exact mul_le_mul' (valuation_le_of_mem_span w hR Z hZ ha) (ih hg)
    · intro a g ha hg
      rw [Subring.coe_add]
      exact (w.map_add _ _).trans (max_le ha hg)

variable (R : Subring Ω) {m : ℕ} (Z : Fin m → R)

def adicCompletionOrderGe (n : ℕ) : Set Ω :=
  {f | ∃ r : ℕ → R, (∀ N, r N ∈ Ideal.span (Set.range Z) ^ n) ∧
    (∀ N, r (N + 1) - r N ∈ Ideal.span (Set.range Z) ^ (N + n)) ∧
    ∀ ε : ℝ≥0, 0 < ε → ∃ N₀, ∀ N, N₀ ≤ N → w (f - r N) < ε}

variable {R Z}

theorem sub_mem_span_pow_of_succ_sub_mem {n : ℕ} {r : ℕ → R} (h : ∀ N, r (N + 1) - r N ∈ Ideal.span (Set.range Z) ^ (N + n)) (N M : ℕ) :
    r (N + M) - r N ∈ Ideal.span (Set.range Z) ^ (N + n) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have e : r (N + (M + 1)) - r N = (r (N + M + 1) - r (N + M)) + (r (N + M) - r N) := by
      rw [← add_assoc]; ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.pow_le_pow_right (by omega) (h (N + M))) ih

theorem valuation_sub_le_pow_of_tendsto (hR : ∀ x : R, w (x : Ω) ≤ 1) {δ : ℝ≥0} (hZ : ∀ k, w (Z k : Ω) ≤ δ) {n : ℕ} {r : ℕ → R} {f : Ω}
    (h : ∀ N, r (N + 1) - r N ∈ Ideal.span (Set.range Z) ^ (N + n))
    (hl : ∀ ε : ℝ≥0, 0 < ε → ∃ N₀, ∀ N, N₀ ≤ N → w (f - r N) < ε) (N : ℕ) :
    w (f - r N) ≤ δ ^ (N + n) := by
  refine AdicExpansion.valuation_le_of_tendsto w (x := fun M => ((r (N + M) - r N : R) : Ω)) (fun ε hε => ?_)
    (fun M => valuation_le_pow_of_mem_span_pow w hR Z hZ _ (sub_mem_span_pow_of_succ_sub_mem h N M))
  obtain ⟨N₀, hN₀⟩ := hl ε hε
  refine ⟨N₀, fun M hM => ?_⟩
  have e : f - (r N : Ω) - ((r (N + M) - r N : R) : Ω) = f - r (N + M) := by push_cast; ring
  rw [e]; exact hN₀ _ (by omega)

theorem valuation_le_pow_of_mem_adicCompletionOrderGe (hR : ∀ x : R, w (x : Ω) ≤ 1) {δ : ℝ≥0} (hZ : ∀ k, w (Z k : Ω) ≤ δ) {n : ℕ} {f : Ω}
    (hf : f ∈ adicCompletionOrderGe w R Z n) : w f ≤ δ ^ n := by
  obtain ⟨r, h0, _, hl⟩ := hf
  exact AdicExpansion.valuation_le_of_tendsto w (x := fun N => (r N : Ω)) hl (fun N => valuation_le_pow_of_mem_span_pow w hR Z hZ n (h0 N))

theorem zero_mem_adicCompletionOrderGe (n : ℕ) : (0 : Ω) ∈ adicCompletionOrderGe w R Z n :=
  ⟨fun _ => 0, fun _ => zero_mem _, fun _ => by simp, fun ε hε => ⟨0, fun _ _ => by simpa using hε⟩⟩

theorem add_mem_adicCompletionOrderGe {n : ℕ} {f g : Ω} (hf : f ∈ adicCompletionOrderGe w R Z n) (hg : g ∈ adicCompletionOrderGe w R Z n) : f + g ∈ adicCompletionOrderGe w R Z n := by
  obtain ⟨r, h0, h1, hl⟩ := hf
  obtain ⟨s, g0, g1, gl⟩ := hg
  refine ⟨fun N => r N + s N, fun N => Ideal.add_mem _ (h0 N) (g0 N), fun N => ?_, fun ε hε => ?_⟩
  · have e : r (N + 1) + s (N + 1) - (r N + s N) = (r (N + 1) - r N) + (s (N + 1) - s N) := by ring
    rw [e]; exact Ideal.add_mem _ (h1 N) (g1 N)
  · obtain ⟨N1, hN1⟩ := hl ε hε
    obtain ⟨N2, hN2⟩ := gl ε hε
    refine ⟨max N1 N2, fun N hN => ?_⟩
    have e : f + g - ((r N + s N : R) : Ω) = (f - r N) + (g - s N) := by push_cast; ring
    rw [e]
    exact w.map_add_lt (hN1 N (le_of_max_le_left hN)) (hN2 N (le_of_max_le_right hN))

theorem mem_adicCompletionOrderGe_of_le {n n' : ℕ} (hn : n' ≤ n) {f : Ω} (hf : f ∈ adicCompletionOrderGe w R Z n) : f ∈ adicCompletionOrderGe w R Z n' := by
  obtain ⟨r, h0, h1, hl⟩ := hf
  exact ⟨r, fun N => Ideal.pow_le_pow_right hn (h0 N), fun N => Ideal.pow_le_pow_right (by omega) (h1 N), hl⟩

theorem mul_mem_adicCompletionOrderGe (hR : ∀ x : R, w (x : Ω) ≤ 1) (s : R) {n : ℕ} {f : Ω} (hf : f ∈ adicCompletionOrderGe w R Z n) :
    (s : Ω) * f ∈ adicCompletionOrderGe w R Z n := by
  obtain ⟨r, h0, h1, hl⟩ := hf
  refine ⟨fun N => s * r N, fun N => Ideal.mul_mem_left _ _ (h0 N), fun N => ?_, fun ε hε => ?_⟩
  · rw [← mul_sub]; exact Ideal.mul_mem_left _ _ (h1 N)
  · obtain ⟨N1, hN1⟩ := hl ε hε
    refine ⟨N1, fun N hN => ?_⟩
    have e : (s : Ω) * f - ((s * r N : R) : Ω) = (s : Ω) * (f - r N) := by push_cast; ring
    rw [e, map_mul]
    exact (mul_le_of_le_one_left zero_le (hR s)).trans_lt (hN1 N hN)

theorem mul_mem_adicCompletionOrderGe_succ (hR : ∀ x : R, w (x : Ω) ≤ 1) (s : R) (hs : s ∈ Ideal.span (Set.range Z)) {n : ℕ} {f : Ω}
    (hf : f ∈ adicCompletionOrderGe w R Z n) : (s : Ω) * f ∈ adicCompletionOrderGe w R Z (n + 1) := by
  obtain ⟨r, h0, h1, hl⟩ := hf
  refine ⟨fun N => s * r N, fun N => ?_, fun N => ?_, fun ε hε => ?_⟩
  · rw [pow_succ']; exact Ideal.mul_mem_mul hs (h0 N)
  · rw [← mul_sub, show N + (n + 1) = (N + n) + 1 by omega, pow_succ']
    exact Ideal.mul_mem_mul hs (h1 N)
  · obtain ⟨N1, hN1⟩ := hl ε hε
    refine ⟨N1, fun N hN => ?_⟩
    have e : (s : Ω) * f - ((s * r N : R) : Ω) = (s : Ω) * (f - r N) := by push_cast; ring
    rw [e, map_mul]
    exact (mul_le_of_le_one_left zero_le (hR s)).trans_lt (hN1 N hN)

theorem coe_mem_adicCompletionOrderGe_zero (a : R) : (a : Ω) ∈ adicCompletionOrderGe w R Z 0 :=
  ⟨fun _ => a, fun _ => by simp, fun _ => by simp, fun ε hε => ⟨0, fun _ _ => by simpa using hε⟩⟩

theorem mem_adicCompletion_of_mem_adicCompletionOrderGe_zero {δ : ℝ≥0} (hδ : δ < 1) (hZ : ∀ k, w (Z k : Ω) ≤ δ) {f : Ω} (hf : f ∈ adicCompletionOrderGe w R Z 0) :
    f ∈ adicCompletion w R := by
  obtain ⟨r, _, h1, hl⟩ := hf
  refine ⟨r, fun N => ?_, hl⟩
  have hle : Ideal.span (Set.range Z) ≤ Ideal.span {x : R | w (x : Ω) < 1} := by
    rw [Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    exact Ideal.subset_span ((hZ k).trans_lt hδ)
  exact Ideal.pow_right_mono hle N (by simpa using h1 N)

theorem exists_valuationHasSum_mem_adicCompletionOrderGe (hc : ThickLocalUniformization.IsCompleteValuation w) (hR : ∀ x : R, w (x : Ω) ≤ 1) {δ : ℝ≥0} (hδ : δ < 1)
    (hZ : ∀ k, w (Z k : Ω) ≤ δ) {g : ℕ → Ω} {mj : ℕ → ℕ} {n : ℕ}
    (hg : ∀ j, g j ∈ adicCompletionOrderGe w R Z (mj j)) (hn : ∀ j, n ≤ mj j) (hj : ∀ j, j ≤ mj j) :
    ∃ s ∈ adicCompletionOrderGe w R Z n, ValuationHasSum w g s := by
  have hgle : ∀ j, w (g j) ≤ δ ^ j := fun j =>
    (valuation_le_pow_of_mem_adicCompletionOrderGe w hR hZ (hg j)).trans (pow_le_pow_right_of_le_one' hδ.le (hj j))
  obtain ⟨s, hs⟩ := WeierstrassPreparation.exists_valuationHasSum_of_tendsto_zero w hc (fun ε hε => by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hδ
    exact ⟨N, fun j hj' => (hgle j).trans_lt ((pow_le_pow_right_of_le_one' hδ.le hj').trans_lt hN)⟩)
  choose r hr0 hr1 hr2 using hg
  refine ⟨s, ⟨fun N => ∑ j ∈ Finset.range (N + n), r j N, fun N => ?_, fun N => ?_, fun ε hε => ?_⟩, hs⟩
  · exact Ideal.sum_mem _ fun j _ => Ideal.pow_le_pow_right (hn j) (hr0 j N)
  · have e : ∑ j ∈ Finset.range (N + 1 + n), r j (N + 1) - ∑ j ∈ Finset.range (N + n), r j N =
        ∑ j ∈ Finset.range (N + n), (r j (N + 1) - r j N) + r (N + n) (N + 1) := by
      rw [show N + 1 + n = N + n + 1 by omega, Finset.sum_range_succ, Finset.sum_sub_distrib]; ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.sum_mem _ fun j _ => ?_) ?_
    · exact Ideal.pow_le_pow_right (by have := hn j; omega) (hr1 j N)
    · exact Ideal.pow_le_pow_right (hj (N + n)) (hr0 (N + n) (N + 1))
  · obtain ⟨N1, hN1⟩ := hs ε hε
    obtain ⟨N2, hN2⟩ := exists_pow_lt_of_lt_one hε hδ
    refine ⟨max N1 N2, fun N hN => ?_⟩
    have e : s - ((∑ j ∈ Finset.range (N + n), r j N : R) : Ω) =
        (s - ∑ j ∈ Finset.range (N + n), g j) + ∑ j ∈ Finset.range (N + n), (g j - r j N) := by
      push_cast; rw [Finset.sum_sub_distrib]; ring
    rw [e]
    refine w.map_add_lt (hN1 _ (by omega)) (w.map_sum_lt hε.ne' fun j _ => ?_)
    refine ((valuation_sub_le_pow_of_tendsto w hR hZ (hr1 j) (hr2 j) N).trans (pow_le_pow_right_of_le_one' hδ.le ?_)).trans_lt
      ((pow_le_pow_right_of_le_one' hδ.le (le_of_max_le_right hN)).trans_lt hN2)
    omega

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.ZetaExpansion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.ZetaExpansion

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (R : Subring Ω) {m : ℕ} (Z : Fin m → R) (ζ : Ω) (b : ℕ)

def HasZetaExpansion (f : Ω) (d : ℕ) : Prop :=
  ∃ Ψ : ℕ → Ω, (∀ k, Ψ k ∈ adicCompletionOrderGe w R Z (max d (k / b))) ∧ ValuationHasSum w (fun k => Ψ k * ζ ^ k) f

variable {R Z ζ b}

theorem hasZetaExpansion_zero (d : ℕ) : HasZetaExpansion w R Z ζ b 0 d :=
  ⟨fun _ => 0, fun _ => zero_mem_adicCompletionOrderGe w _, AdicExpansion.valuationHasSum_congr w (fun _ => by simp) (WeierstrassPreparation.valuationHasSum_zero w)⟩

theorem hasZetaExpansion_add {f g : Ω} {d : ℕ} (hf : HasZetaExpansion w R Z ζ b f d) (hg : HasZetaExpansion w R Z ζ b g d) : HasZetaExpansion w R Z ζ b (f + g) d := by
  obtain ⟨Ψ, h1, h2⟩ := hf
  obtain ⟨Φ, g1, g2⟩ := hg
  exact ⟨fun k => Ψ k + Φ k, fun k => add_mem_adicCompletionOrderGe w (h1 k) (g1 k),
    AdicExpansion.valuationHasSum_congr w (fun k => by ring) (WeierstrassPreparation.valuationHasSum_add w h2 g2)⟩

theorem hasZetaExpansion_finsetSum {ι : Type*} (T : Finset ι) {f : ι → Ω} {d : ℕ} (hf : ∀ i ∈ T, HasZetaExpansion w R Z ζ b (f i) d) :
    HasZetaExpansion w R Z ζ b (∑ i ∈ T, f i) d := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using hasZetaExpansion_zero w d
  | insert i T hi ih =>
    rw [Finset.sum_insert hi]
    exact hasZetaExpansion_add w (hf i (Finset.mem_insert_self _ _)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem hasZetaExpansion_mono {f : Ω} {d d' : ℕ} (hd : d' ≤ d) (hf : HasZetaExpansion w R Z ζ b f d) : HasZetaExpansion w R Z ζ b f d' := by
  obtain ⟨Ψ, h1, h2⟩ := hf
  exact ⟨Ψ, fun k => mem_adicCompletionOrderGe_of_le w (max_le_max hd le_rfl) (h1 k), h2⟩

theorem hasZetaExpansion_coe (a : R) : HasZetaExpansion w R Z ζ b (a : Ω) 0 := by
  refine ⟨fun k => if k = 0 then (a : Ω) else 0, fun k => ?_, fun ε hε => ⟨1, fun M hM => ?_⟩⟩
  · by_cases hk : k = 0
    · subst hk; simpa using coe_mem_adicCompletionOrderGe_zero w (Z := Z) a
    · beta_reduce; simp only [if_neg hk]; exact zero_mem_adicCompletionOrderGe w _
  · obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [Finset.sum_range_succ']
    have : ∑ i ∈ Finset.range M', (if i + 1 = 0 then (a : Ω) else 0) * ζ ^ (i + 1) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp
    rw [this]; simpa using hε

theorem hasZetaExpansion_mul_zetaPow_succ (hR : ∀ x : R, w (x : Ω) ≤ 1) (hb : 0 < b) (s : R) (hs : s ∈ Ideal.span (Set.range Z))
    {B : ℕ} (hB : B ≤ b) {f : Ω} {d : ℕ} (hf : HasZetaExpansion w R Z ζ b f d) :
    HasZetaExpansion w R Z ζ b ((s : Ω) * ζ ^ B * f) (d + 1) := by
  obtain ⟨Ψ, h1, h2⟩ := hf
  refine ⟨fun k => if B ≤ k then (s : Ω) * Ψ (k - B) else 0, fun k => ?_, ?_⟩
  · beta_reduce
    by_cases hk : B ≤ k
    · simp only [if_pos hk]
      refine mem_adicCompletionOrderGe_of_le w ?_ (mul_mem_adicCompletionOrderGe_succ w hR s hs (h1 (k - B)))
      have hq : k / b ≤ (k - B) / b + 1 := by
        rw [← Nat.add_div_right _ hb]; exact Nat.div_le_div_right (by omega)
      generalize k / b = q1 at hq
      generalize (k - B) / b = q2 at hq
      omega
    · simp only [if_neg hk]; exact zero_mem_adicCompletionOrderGe w _
  · have h3 := AdicExpansion.valuationHasSum_mul_left w ((s : Ω) * ζ ^ B) (WeierstrassPreparation.valuationHasSum_shift w h2 B)
    refine AdicExpansion.valuationHasSum_congr w (fun k => ?_) h3
    show _ = (if B ≤ k then (s : Ω) * Ψ (k - B) else 0) * ζ ^ k
    by_cases hk : B ≤ k
    · simp only [if_pos hk]
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [Nat.add_sub_cancel_left, pow_add]; ring
    · simp only [if_neg hk]; ring

theorem hasZetaExpansion_of_valuationHasSum (hc : ThickLocalUniformization.IsCompleteValuation w) (hR : ∀ x : R, w (x : Ω) ≤ 1) {δ : ℝ≥0} (hδ : δ < 1)
    (hZ : ∀ k, w (Z k : Ω) ≤ δ) (hζ : w ζ = 1) {f : ℕ → Ω} {F : Ω} {d : ℕ}
    (hf : ∀ j, HasZetaExpansion w R Z ζ b (f j) (d + j)) (hF : ValuationHasSum w f F) : HasZetaExpansion w R Z ζ b F d := by
  choose Ψ hΨ hΨs using hf
  have hcol : ∀ k, ∃ s ∈ adicCompletionOrderGe w R Z (max d (k / b)), ValuationHasSum w (fun j => Ψ j k) s := fun k =>
    exists_valuationHasSum_mem_adicCompletionOrderGe w hc hR hδ hZ (mj := fun j => max (d + j) (k / b)) (fun j => hΨ j k)
      (fun j => max_le_max (Nat.le_add_right _ _) le_rfl) (fun j => le_max_of_le_left (Nat.le_add_left _ _))
  choose Φ hΦ hΦs using hcol
  refine ⟨Φ, hΦ, fun ε hε => ?_⟩
  obtain ⟨J1, hJ1⟩ := hF ε hε
  obtain ⟨J2, hJ2⟩ := exists_pow_lt_of_lt_one hε hδ
  choose Mf hMf using fun j => hΨs j ε hε
  refine ⟨(Finset.range (max J1 J2)).sup Mf, fun M hM => ?_⟩
  have e1 : ∑ j ∈ Finset.range (max J1 J2), (f j - ∑ k ∈ Finset.range M, Ψ j k * ζ ^ k) =
      ∑ j ∈ Finset.range (max J1 J2), f j -
        ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range (max J1 J2), Ψ j k * ζ ^ k := by
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
  have e2 : ∑ k ∈ Finset.range M, ((∑ j ∈ Finset.range (max J1 J2), Ψ j k) - Φ k) * ζ ^ k =
      ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range (max J1 J2), Ψ j k * ζ ^ k -
        ∑ k ∈ Finset.range M, Φ k * ζ ^ k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [sub_mul, Finset.sum_mul]
  have key : F - ∑ k ∈ Finset.range M, Φ k * ζ ^ k =
      (F - ∑ j ∈ Finset.range (max J1 J2), f j) +
      ∑ j ∈ Finset.range (max J1 J2), (f j - ∑ k ∈ Finset.range M, Ψ j k * ζ ^ k) +
      ∑ k ∈ Finset.range M, ((∑ j ∈ Finset.range (max J1 J2), Ψ j k) - Φ k) * ζ ^ k := by
    rw [e1, e2]; ring
  rw [key]
  refine w.map_add_lt (w.map_add_lt (hJ1 _ (le_max_left _ _)) ?_) ?_
  · exact w.map_sum_lt hε.ne' fun j hj => hMf j M ((Finset.le_sup hj).trans hM)
  · refine w.map_sum_lt hε.ne' fun k _ => ?_
    rw [map_mul, map_pow, hζ, one_pow, mul_one, Valuation.map_sub_swap]
    refine (AdicExpansion.valuation_sub_partialSum_le w (hΦs k) (max J1 J2) (B := δ ^ (max J1 J2)) (fun j hj => ?_)).trans_lt
      ((pow_le_pow_right_of_le_one' hδ.le (le_max_right _ _)).trans_lt hJ2)
    exact (valuation_le_pow_of_mem_adicCompletionOrderGe w hR hZ (hΨ j k)).trans (pow_le_pow_right_of_le_one' hδ.le
      (hj.trans ((Nat.le_add_left _ _).trans (le_max_left _ _))))

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.ZetaExpansion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.ZetaExpansion

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {R : Subring Ω} {m : ℕ} {Z : Fin m → R} {ζ : Ω} {b : ℕ}

def approxRemainder {Rs : Subring Ω} (Pc : ℕ → Rs → Rs) (d : ℕ) (f : Rs) : ℕ → Rs
  | 0 => f
  | n + 1 => approxRemainder Pc d f n - Pc (d + n) (approxRemainder Pc d f n)

theorem exists_hasZetaExpansion_sub_mem_span_pow_succ (hR : ∀ x : R, w (x : Ω) ≤ 1) (hb : 0 < b) {Rs : Subring Ω} {ms : ℕ} (zs : Fin ms → Rs)
    (hsplit : ∀ k, ∃ s : R, s ∈ Ideal.span (Set.range Z) ∧ ∃ B, B ≤ b ∧ (zs k : Ω) = (s : Ω) * ζ ^ B)
    (hstep : ∀ f : Rs, ∃ a : Rs, (a : Ω) ∈ R ∧ f - a ∈ Ideal.span (Set.range zs)) (d : ℕ) :
    ∀ f : Rs, f ∈ Ideal.span (Set.range zs) ^ d →
      ∃ P : Rs, HasZetaExpansion w R Z ζ b (P : Ω) d ∧ f - P ∈ Ideal.span (Set.range zs) ^ (d + 1) := by
  induction d with
  | zero =>
    intro f _
    obtain ⟨a, ha, hfa⟩ := hstep f
    exact ⟨a, hasZetaExpansion_coe w (R := R) ⟨a, ha⟩, by simpa using hfa⟩
  | succ d ih =>
    intro f hf
    rw [pow_succ'] at hf
    refine Submodule.mul_induction_on (C := fun f : Rs => ∃ P : Rs, HasZetaExpansion w R Z ζ b (P : Ω) (d + 1) ∧
      f - P ∈ Ideal.span (Set.range zs) ^ (d + 1 + 1)) hf ?_ ?_
    · intro a ha g hg
      obtain ⟨t, ht⟩ := Ideal.mem_span_range_iff_exists_fun.1 ha
      choose P hPE hPm using fun k => ih (t k * g) (Ideal.mul_mem_left _ _ hg)
      refine ⟨∑ k, zs k * P k, ?_, ?_⟩
      · push_cast
        refine hasZetaExpansion_finsetSum w _ fun k _ => ?_
        obtain ⟨s, hs, B, hB, hzk⟩ := hsplit k
        rw [hzk]
        exact hasZetaExpansion_mul_zetaPow_succ w hR hb s hs hB (hPE k)
      · have e : a * g - ∑ k, zs k * P k = ∑ k, zs k * (t k * g - P k) := by
          rw [← ht, Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
        rw [e, pow_succ' _ (d + 1)]
        exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_mul (Ideal.subset_span ⟨k, rfl⟩) (hPm k)
    · rintro x y ⟨Px, hx1, hx2⟩ ⟨Py, hy1, hy2⟩
      refine ⟨Px + Py, by push_cast; exact hasZetaExpansion_add w hx1 hy1, ?_⟩
      have e : x + y - (Px + Py) = (x - Px) + (y - Py) := by ring
      rw [e]; exact Ideal.add_mem _ hx2 hy2

theorem hasZetaExpansion_of_mem_span_pow (hc : ThickLocalUniformization.IsCompleteValuation w) (hR : ∀ x : R, w (x : Ω) ≤ 1) {δ : ℝ≥0} (hδ : δ < 1)
    (hZ : ∀ k, w (Z k : Ω) ≤ δ) (hζ : w ζ = 1) (hb : 0 < b) {Rs : Subring Ω} (hRs : ∀ x : Rs, w (x : Ω) ≤ 1)
    {ms : ℕ} (zs : Fin ms → Rs) (hzs : ∀ k, w (zs k : Ω) ≤ δ)
    (hsplit : ∀ k, ∃ s : R, s ∈ Ideal.span (Set.range Z) ∧ ∃ B, B ≤ b ∧ (zs k : Ω) = (s : Ω) * ζ ^ B)
    (hstep : ∀ f : Rs, ∃ a : Rs, (a : Ω) ∈ R ∧ f - a ∈ Ideal.span (Set.range zs)) (d : ℕ) (f : Rs)
    (hf : f ∈ Ideal.span (Set.range zs) ^ d) : HasZetaExpansion w R Z ζ b (f : Ω) d := by
  have step' : ∀ (e : ℕ) (f : Rs), ∃ P : Rs, f ∈ Ideal.span (Set.range zs) ^ e →
      HasZetaExpansion w R Z ζ b (P : Ω) e ∧ f - P ∈ Ideal.span (Set.range zs) ^ (e + 1) := by
    intro e f
    by_cases h : f ∈ Ideal.span (Set.range zs) ^ e
    · obtain ⟨P, hP⟩ := exists_hasZetaExpansion_sub_mem_span_pow_succ w hR hb zs hsplit hstep e f h
      exact ⟨P, fun _ => hP⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose Pc hPc using step'
  have hrem : ∀ n, approxRemainder Pc d f n ∈ Ideal.span (Set.range zs) ^ (d + n) := by
    intro n
    induction n with
    | zero => simpa [approxRemainder] using hf
    | succ n ih => exact (hPc (d + n) _ ih).2
  have hsum : ∀ N, (f : Ω) = ∑ n ∈ Finset.range N, (Pc (d + n) (approxRemainder Pc d f n) : Ω) +
      (approxRemainder Pc d f N : Ω) := by
    intro N
    induction N with
    | zero => simp [approxRemainder]
    | succ N ih =>
      conv_lhs => rw [ih]
      rw [Finset.sum_range_succ]
      simp only [approxRemainder]
      push_cast; ring
  refine hasZetaExpansion_of_valuationHasSum w hc hR hδ hZ hζ (f := fun n => (Pc (d + n) (approxRemainder Pc d f n) : Ω))
    (fun n => (hPc (d + n) _ (hrem n)).1) (fun ε hε => ?_)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hδ
  refine ⟨N, fun M hM => ?_⟩
  have e : (f : Ω) - ∑ n ∈ Finset.range M, (Pc (d + n) (approxRemainder Pc d f n) : Ω) = (approxRemainder Pc d f M : Ω) := by
    rw [hsum M]; ring
  rw [e]
  exact ((valuation_le_pow_of_mem_span_pow w hRs zs hzs _ (hrem M)).trans (pow_le_pow_right_of_le_one' hδ.le (by omega))).trans_lt hN

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.ZetaExpansion
