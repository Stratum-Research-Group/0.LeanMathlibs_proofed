import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ToricRefinementOfChain
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialFractionClosure
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChainToZeroPotential
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ClosedBallIdeal
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.SimpleRootMonomialClosure
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ResidueFieldLift
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ValuationSummation
open scoped NNReal IntermediateField

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.StepCompletionInclusions

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (R : Subring Ω)

theorem mul_mem_adicCompletion {f g : Ω} (hf : f ∈ adicCompletion w R) (hg : g ∈ adicCompletion w R) : f * g ∈ adicCompletion w R := by
  obtain ⟨r, hr, hrl⟩ := hf
  obtain ⟨s, hs, hsl⟩ := hg
  refine ⟨fun N => r N * s N, fun N => ?_, fun ε hε => ?_⟩
  · have : r (N + 1) * s (N + 1) - r N * s N =
        r (N + 1) * (s (N + 1) - s N) + (r (N + 1) - r N) * s N := by ring
    rw [this]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hs N)) (Ideal.mul_mem_right _ _ (hr N))
  · set M : ℝ≥0 := max (w f) (max (w g) 1) with hMdef
    have hM1 : 1 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    have hM0 : 0 < M := lt_of_lt_of_le one_pos hM1
    set δ : ℝ≥0 := min (ε / M) 1 with hδdef
    have hδ : 0 < δ := lt_min (div_pos hε hM0) one_pos
    obtain ⟨N1, h1⟩ := hrl δ hδ
    obtain ⟨N2, h2⟩ := hsl δ hδ
    refine ⟨max N1 N2, fun N hN => ?_⟩
    have a1 := h1 N (le_of_max_le_left hN)
    have a2 := h2 N (le_of_max_le_right hN)
    have hsN : w (s N : Ω) ≤ M := by
      have e : (s N : Ω) = g - (g - s N) := by ring
      rw [e]; refine (w.map_sub _ _).trans (max_le ?_ ?_)
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact a2.le.trans ((min_le_right _ _).trans hM1)
    have hδM : δ * M ≤ ε := by
      calc δ * M ≤ ε / M * M := mul_le_mul_of_nonneg_right (min_le_left _ _) zero_le
        _ = ε := div_mul_cancel₀ ε hM0.ne'
    have e : f * g - ((r N * s N : R) : Ω) = f * (g - s N) + (f - r N) * s N := by push_cast; ring
    rw [e]
    refine w.map_add_lt ?_ ?_
    · rw [map_mul]
      calc w f * w (g - s N) ≤ M * w (g - s N) := mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le
        _ < M * δ := mul_lt_mul_of_pos_left a2 hM0
        _ = δ * M := mul_comm _ _
        _ ≤ ε := hδM
    · rw [map_mul]
      calc w (f - r N) * w (s N) ≤ w (f - r N) * M := mul_le_mul_of_nonneg_left hsN zero_le
        _ < δ * M := mul_lt_mul_of_pos_right a1 hM0
        _ ≤ ε := hδM

theorem one_mem_adicCompletion : (1 : Ω) ∈ adicCompletion w R := AdicCompletionMembership.mem_adicCompletion_of_mem w R R.one_mem

theorem pow_mem_adicCompletion {f : Ω} (hf : f ∈ adicCompletion w R) (n : ℕ) : f ^ n ∈ adicCompletion w R := by
  induction n with
  | zero => simpa using one_mem_adicCompletion w R
  | succ n ih => rw [pow_succ]; exact mul_mem_adicCompletion w R ih hf

theorem zpow_mem_adicCompletion {f : Ω} (hf : f ∈ adicCompletion w R) (hfi : f⁻¹ ∈ adicCompletion w R) (n : ℤ) : f ^ n ∈ adicCompletion w R := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem_adicCompletion w R hf n
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact pow_mem_adicCompletion w R hfi _

theorem prod_mem_adicCompletion {ι : Type*} (s : Finset ι) (g : ι → Ω) (hg : ∀ i ∈ s, g i ∈ adicCompletion w R) :
    ∏ i ∈ s, g i ∈ adicCompletion w R := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_adicCompletion w R
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_mem_adicCompletion w R (hg a (Finset.mem_insert_self a s)) (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

end

theorem prod_zpow_eq_zpow_sum {Ω : Type u} [Field Ω] {ι : Type*} (s : Finset ι) (y : Ω) (c : ι → ℤ)
    (h : y ≠ 0 ∨ ∀ i ∈ s, c i = 0) : ∏ i ∈ s, y ^ c i = y ^ ∑ i ∈ s, c i := by
  classical
  rcases h with h | h
  · induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ h]
  · rw [Finset.sum_eq_zero h, zpow_zero]
    exact Finset.prod_eq_one fun i hi => by rw [h i hi, zpow_zero]

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.StepCompletionInclusions

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.StepCompletionInclusions

theorem monomialTransfersOfHatSubset : MonomialTransfersOfHatSubset.{u} := by
  intro Ω _ w R R' r r' x x' hsub hx f hf
  obtain ⟨e, he, he0, hei, a, rfl⟩ := hf
  choose E hE hE0 hEi A hA using hx
  by_cases hz : ∃ i, a i ≠ 0 ∧ x i = 0
  · obtain ⟨i, hai, hxi⟩ := hz
    have f0 : e * ∏ i, x i ^ a i = 0 := by
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hxi, zero_zpow _ hai]), mul_zero]
    have hP : ∏ j, x' j ^ A i j = 0 := by
      have := hA i
      rw [hxi] at this
      rcases mul_eq_zero.mp this.symm with h | h
      · exact absurd h (hE0 i)
      · exact h
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hP
    have hj' : x' j = 0 := by
      by_contra hne; exact zpow_ne_zero _ hne hj
    rw [f0]
    refine ⟨1, one_mem_adicCompletion w R', one_ne_zero, by simpa using one_mem_adicCompletion w R', Pi.single j 1, ?_⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj']), mul_zero]
  · push Not at hz
    have hzero : ∀ j, x' j = 0 → ∀ i, A i j * a i = 0 := by
      intro j hj i
      by_cases hai : a i = 0
      · simp [hai]
      · have hxi := hz i hai
        by_contra hne
        have hAij : A i j ≠ 0 := fun h => hne (by simp [h])
        apply hxi
        rw [hA i, Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj, zero_zpow _ hAij]), mul_zero]
    refine ⟨e * ∏ i, E i ^ a i, ?_, ?_, ?_, fun j => ∑ i, A i j * a i, ?_⟩
    · exact mul_mem_adicCompletion w R' (hsub he) (prod_mem_adicCompletion w R' _ _ fun i _ => zpow_mem_adicCompletion w R' (hE i) (hEi i) (a i))
    · exact mul_ne_zero he0 (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hE0 i))
    · rw [mul_inv, ← Finset.prod_inv_distrib]
      refine mul_mem_adicCompletion w R' (hsub hei) (prod_mem_adicCompletion w R' _ _ fun i _ => ?_)
      rw [← inv_zpow]
      exact zpow_mem_adicCompletion w R' (hEi i) (by simpa using hE i) (a i)
    · have step : ∏ i, x i ^ a i = (∏ i, E i ^ a i) * ∏ j, ∏ i, x' j ^ (A i j * a i) := by
        rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hA i, mul_zpow, ← Finset.prod_zpow]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [zpow_mul]
      rw [step, mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun j _ => ?_
      refine prod_zpow_eq_zpow_sum _ _ _ ?_
      by_cases hj : x' j = 0
      · exact Or.inr fun i _ => hzero j hj i
      · exact Or.inl hj

theorem boundaryCoordIsMonomial (p : ℕ) [Fact p.Prime] : BoundaryCoordIsMonomial.{u} p := by
  intro Ω _ _ w κ l C i
  refine ⟨((C.x i : C.S) : l), rfl, 1, Pi.single i 1, ?_⟩
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.StepCompletionInclusions

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

abbrev smallValueIdeal (R : Subring Ω) : Ideal R := Ideal.span {x : R | w (x : Ω) < 1}

def IsAdicLimitInPow (R : Subring Ω) (K : ℕ) (f : Ω) : Prop :=
  ∃ r : ℕ → R, (∀ N, r N ∈ smallValueIdeal w R ^ K) ∧ (∀ N, r (N + 1) - r N ∈ smallValueIdeal w R ^ (N + K)) ∧
    ∀ ε : ℝ≥0, 0 < ε → ∃ N₀, ∀ N, N₀ ≤ N → w (f - r N) < ε

theorem valuation_converges_add {f g : Ω} {a b : ℕ → Ω}
    (ha : ∀ ε : ℝ≥0, 0 < ε → ∃ N₀, ∀ N, N₀ ≤ N → w (f - a N) < ε)
    (hb : ∀ ε : ℝ≥0, 0 < ε → ∃ N₀, ∀ N, N₀ ≤ N → w (g - b N) < ε) :
    ∀ ε : ℝ≥0, 0 < ε → ∃ N₀, ∀ N, N₀ ≤ N → w (f + g - (a N + b N)) < ε := by
  intro ε hε
  obtain ⟨N1, h1⟩ := ha ε hε
  obtain ⟨N2, h2⟩ := hb ε hε
  refine ⟨max N1 N2, fun N hN => ?_⟩
  have e : f + g - (a N + b N) = (f - a N) + (g - b N) := by ring
  rw [e]
  exact w.map_add_lt (h1 N (le_of_max_le_left hN)) (h2 N (le_of_max_le_right hN))

theorem valuation_converges_mul {f g : Ω} {a b : ℕ → Ω}
    (ha : ∀ ε : ℝ≥0, 0 < ε → ∃ N₀, ∀ N, N₀ ≤ N → w (f - a N) < ε)
    (hb : ∀ ε : ℝ≥0, 0 < ε → ∃ N₀, ∀ N, N₀ ≤ N → w (g - b N) < ε) :
    ∀ ε : ℝ≥0, 0 < ε → ∃ N₀, ∀ N, N₀ ≤ N → w (f * g - a N * b N) < ε := by
  intro ε hε
  set M : ℝ≥0 := max (w f) (max (w g) 1) with hMdef
  have hM1 : 1 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hM0 : 0 < M := lt_of_lt_of_le one_pos hM1
  set δ : ℝ≥0 := min (ε / M) 1 with hδdef
  have hδ : 0 < δ := lt_min (div_pos hε hM0) one_pos
  obtain ⟨N1, h1⟩ := ha δ hδ
  obtain ⟨N2, h2⟩ := hb δ hδ
  refine ⟨max N1 N2, fun N hN => ?_⟩
  have a1 := h1 N (le_of_max_le_left hN)
  have a2 := h2 N (le_of_max_le_right hN)
  have hsN : w (b N) ≤ M := by
    have e : b N = g - (g - b N) := by ring
    rw [e]; refine (w.map_sub _ _).trans (max_le ?_ ?_)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact a2.le.trans ((min_le_right _ _).trans hM1)
  have hδM : δ * M ≤ ε := by
    calc δ * M ≤ ε / M * M := mul_le_mul_of_nonneg_right (min_le_left _ _) zero_le
      _ = ε := div_mul_cancel₀ ε hM0.ne'
  have e : f * g - a N * b N = f * (g - b N) + (f - a N) * b N := by ring
  rw [e]
  refine w.map_add_lt ?_ ?_
  · rw [map_mul]
    calc w f * w (g - b N) ≤ M * w (g - b N) := mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le
      _ < M * δ := mul_lt_mul_of_pos_left a2 hM0
      _ = δ * M := mul_comm _ _
      _ ≤ ε := hδM
  · rw [map_mul]
    calc w (f - a N) * w (b N) ≤ w (f - a N) * M := mul_le_mul_of_nonneg_left hsN zero_le
      _ < δ * M := mul_lt_mul_of_pos_right a1 hM0
      _ ≤ ε := hδM

variable (R : Subring Ω)

theorem isAdicLimitInPow_zero_of_mem_adicCompletion {f : Ω} (hf : f ∈ adicCompletion w R) : IsAdicLimitInPow w R 0 f := by
  obtain ⟨r, hr, hl⟩ := hf
  exact ⟨r, fun N => by simp, fun N => by simpa using hr N, hl⟩

theorem zero_isAdicLimitInPow (K : ℕ) : IsAdicLimitInPow w R K 0 :=
  ⟨fun _ => 0, fun _ => Ideal.zero_mem _, fun _ => by simp, fun ε hε => ⟨0, fun N _ => by simpa using hε⟩⟩

theorem isAdicLimitInPow_add {K : ℕ} {f g : Ω} (hf : IsAdicLimitInPow w R K f) (hg : IsAdicLimitInPow w R K g) : IsAdicLimitInPow w R K (f + g) := by
  obtain ⟨r, hr0, hr, hrl⟩ := hf
  obtain ⟨s, hs0, hs, hsl⟩ := hg
  refine ⟨fun N => r N + s N, fun N => Ideal.add_mem _ (hr0 N) (hs0 N), fun N => ?_, ?_⟩
  · have : r (N + 1) + s (N + 1) - (r N + s N) = (r (N + 1) - r N) + (s (N + 1) - s N) := by ring
    rw [this]; exact Ideal.add_mem _ (hr N) (hs N)
  · intro ε hε
    obtain ⟨N₀, h⟩ := valuation_converges_add w hrl hsl ε hε
    exact ⟨N₀, fun N hN => by push_cast; exact h N hN⟩

theorem isAdicLimitInPow_mul {K L : ℕ} {f g : Ω} (hf : IsAdicLimitInPow w R K f) (hg : IsAdicLimitInPow w R L g) : IsAdicLimitInPow w R (K + L) (f * g) := by
  obtain ⟨r, hr0, hr, hrl⟩ := hf
  obtain ⟨s, hs0, hs, hsl⟩ := hg
  refine ⟨fun N => r N * s N, fun N => ?_, fun N => ?_, ?_⟩
  · rw [pow_add]; exact Ideal.mul_mem_mul (hr0 N) (hs0 N)
  · have : r (N + 1) * s (N + 1) - r N * s N =
        r (N + 1) * (s (N + 1) - s N) + (r (N + 1) - r N) * s N := by ring
    rw [this]
    refine Ideal.add_mem _ ?_ ?_
    · have h1 := Ideal.mul_mem_mul (hr0 (N + 1)) (hs N)
      rw [← pow_add] at h1
      exact Ideal.pow_le_pow_right (by omega) h1
    · have h1 := Ideal.mul_mem_mul (hr N) (hs0 N)
      rw [← pow_add] at h1
      exact Ideal.pow_le_pow_right (by omega) h1
  · intro ε hε
    obtain ⟨N₀, h⟩ := valuation_converges_mul w hrl hsl ε hε
    exact ⟨N₀, fun N hN => by push_cast; exact h N hN⟩

theorem isAdicLimitInPow_one_of_valuation_lt_one {x : Ω} (hx : x ∈ adicCompletion w R) (hx1 : w x < 1) : IsAdicLimitInPow w R 1 x := by
  obtain ⟨r, hr, hl⟩ := hx
  obtain ⟨N₀, hN₀⟩ := hl 1 one_pos
  refine ⟨fun N => r (N + N₀ + 1), fun N => ?_, fun N => ?_, fun ε hε => ?_⟩
  · rw [pow_one]
    refine Ideal.subset_span ?_
    show w (r (N + N₀ + 1) : Ω) < 1
    have e : (r (N + N₀ + 1) : Ω) = x - (x - r (N + N₀ + 1)) := by ring
    rw [e]
    exact lt_of_le_of_lt (w.map_sub _ _) (max_lt hx1 (hN₀ _ (by omega)))
  · have e : N + 1 + N₀ + 1 = N + N₀ + 1 + 1 := by omega
    show r (N + 1 + N₀ + 1) - r (N + N₀ + 1) ∈ _
    rw [e]
    exact Ideal.pow_le_pow_right (by omega) (hr (N + N₀ + 1))
  · obtain ⟨N₁, h⟩ := hl ε hε
    exact ⟨N₁, fun N hN => h _ (by omega)⟩

theorem sub_base_mem_pow_of_succ_sub_mem_pow {I : Ideal R} {s : ℕ → R} {n : ℕ} (hs : ∀ k, s (k + 1) - s k ∈ I ^ (k + n)) (M a : ℕ)
    (ha : M ≤ a) : s a - s M ∈ I ^ M := by
  induction a, ha using Nat.le_induction with
  | base => simp
  | succ a hMa ih =>
    have e : s (a + 1) - s M = (s (a + 1) - s a) + (s a - s M) := by abel
    rw [e]
    exact Ideal.add_mem _ (Ideal.pow_le_pow_right (by omega) (hs a)) ih

theorem sub_mem_pow_of_succ_sub_mem_pow {I : Ideal R} {s : ℕ → R} {n : ℕ} (hs : ∀ k, s (k + 1) - s k ∈ I ^ (k + n)) (M a b : ℕ)
    (ha : M ≤ a) (hb : M ≤ b) : s a - s b ∈ I ^ M := by
  have e : s a - s b = (s a - s M) - (s b - s M) := by abel
  rw [e]
  exact Ideal.sub_mem _ (sub_base_mem_pow_of_succ_sub_mem_pow R hs M a ha) (sub_base_mem_pow_of_succ_sub_mem_pow R hs M b hb)

end

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {R₁ R₂ : Subring Ω}

def adicLimitIdeal (h : (R₁ : Set Ω) ⊆ adicCompletion w R₂) (K : ℕ) : Ideal R₁ where
  carrier := {x | IsAdicLimitInPow w R₂ K (x : Ω)}
  zero_mem' := by simpa using zero_isAdicLimitInPow w R₂ K
  add_mem' := by
    intro a b ha hb
    simpa using isAdicLimitInPow_add w R₂ ha hb
  smul_mem' := by
    intro c x hx
    have hc := isAdicLimitInPow_zero_of_mem_adicCompletion w R₂ (h c.2)
    have := isAdicLimitInPow_mul w R₂ hc hx
    rw [zero_add] at this
    simpa using this

theorem smallValueIdeal_pow_le_adicLimitIdeal (h : (R₁ : Set Ω) ⊆ adicCompletion w R₂) (N : ℕ) : smallValueIdeal w R₁ ^ N ≤ adicLimitIdeal w h N := by
  induction N with
  | zero =>
    intro x _
    exact isAdicLimitInPow_zero_of_mem_adicCompletion w R₂ (h x.2)
  | succ N ih =>
    rw [pow_succ]
    refine Ideal.mul_le.mpr fun a ha b hb => ?_
    have hb1 : b ∈ adicLimitIdeal w h 1 := by
      refine (Ideal.span_le.mpr ?_) hb
      intro x hx
      exact isAdicLimitInPow_one_of_valuation_lt_one w R₂ (h x.2) hx
    show IsAdicLimitInPow w R₂ (N + 1) ((a * b : R₁) : Ω)
    have := isAdicLimitInPow_mul w R₂ (ih ha) hb1
    simpa using this

theorem adicCompletion_subset_of_subset (h : (R₁ : Set Ω) ⊆ adicCompletion w R₂) : adicCompletion w R₁ ⊆ adicCompletion w R₂ := by
  rintro f ⟨g, hg, hgl⟩
  have hd : ∀ n, IsAdicLimitInPow w R₂ n ((g (n + 1) - g n : R₁) : Ω) := fun n => smallValueIdeal_pow_le_adicLimitIdeal w h n (hg n)
  choose t ht0 ht htl using hd
  obtain ⟨t', -, ht', ht'l⟩ := isAdicLimitInPow_zero_of_mem_adicCompletion w R₂ (h (g 0).2)
  have hpos : ∀ N : ℕ, (0 : ℝ≥0) < (1 / 2 : ℝ≥0) ^ N := fun N => pow_pos (by norm_num) N
  have H1 : ∀ n N : ℕ, ∃ N₀, ∀ k, N₀ ≤ k → w (((g (n + 1) - g n : R₁) : Ω) - t n k) < (1 / 2 : ℝ≥0) ^ N :=
    fun n N => htl n _ (hpos N)
  choose K1 hK1 using H1
  have H0 : ∀ N : ℕ, ∃ N₀, ∀ k, N₀ ≤ k → w ((g 0 : Ω) - t' k) < (1 / 2 : ℝ≥0) ^ N :=
    fun N => ht'l _ (hpos N)
  choose K0 hK0 using H0
  let k : ℕ → ℕ := fun N => N + K0 N + ∑ n ∈ Finset.range N, K1 n N
  have hkN : ∀ N, N ≤ k N := fun N => by simp only [k]; omega
  have hk0 : ∀ N, K0 N ≤ k N := fun N => by simp only [k]; omega
  have hk1 : ∀ N, ∀ n ∈ Finset.range N, K1 n N ≤ k N := by
    intro N n hn
    have := Finset.single_le_sum (f := fun n => K1 n N) (fun _ _ => Nat.zero_le _) hn
    simp only [k]; omega
  let r' : ℕ → R₂ := fun N => t' (k N) + ∑ n ∈ Finset.range N, t n (k N)
  refine ⟨r', fun N => ?_, fun ε hε => ?_⟩
  · have e : r' (N + 1) - r' N = (t' (k (N + 1)) - t' (k N)) +
        ∑ n ∈ Finset.range N, (t n (k (N + 1)) - t n (k N)) + t N (k (N + 1)) := by
      simp only [r', Finset.sum_range_succ, Finset.sum_sub_distrib]; ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
    · exact sub_mem_pow_of_succ_sub_mem_pow R₂ (n := 0) (fun k => by simpa using ht' k) N _ _ (by have := hkN (N + 1); omega) (hkN N)
    · refine Ideal.sum_mem _ fun n _ => ?_
      exact sub_mem_pow_of_succ_sub_mem_pow R₂ (ht n) N _ _ (by have := hkN (N + 1); omega) (hkN N)
    · exact ht0 N _
  · obtain ⟨N₁, hN₁⟩ := hgl ε hε
    obtain ⟨N₂, hN₂⟩ := NNReal.exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ≥0) < 1)
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    have hεN : (1 / 2 : ℝ≥0) ^ N < ε :=
      lt_of_le_of_lt (pow_le_pow_of_le_one zero_le (by norm_num) (le_of_max_le_right hN)) hN₂
    have hsum : (g N : Ω) = (g 0 : Ω) + ∑ n ∈ Finset.range N, ((g (n + 1) - g n : R₁) : Ω) := by
      push_cast
      rw [Finset.sum_range_sub (fun n => (g n : Ω))]; ring
    have e : f - (r' N : Ω) = (f - g N) + (((g 0 : Ω) - t' (k N)) +
        ∑ n ∈ Finset.range N, (((g (n + 1) - g n : R₁) : Ω) - t n (k N))) := by
      simp only [r']
      push_cast
      rw [Finset.sum_sub_distrib, hsum]
      push_cast
      ring
    rw [e]
    refine w.map_add_lt (hN₁ N (le_of_max_le_left hN)) (w.map_add_lt ?_ ?_)
    · exact lt_of_lt_of_le (hK0 N _ (hk0 N)) hεN.le
    · exact lt_of_lt_of_le (w.map_sum_lt (hpos N).ne' fun n hn => hK1 n N _ (hk1 N n hn)) hεN.le

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.StepCompletionInclusions

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.StepCompletionInclusions

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ : Subfield Ω} {l : IntermediateField κ Ω}

theorem boundary_ne_param (C : CoordinateChart p w κ l) (i : Fin (Desingularization.rationalRank (Desingularization.restrict w l))) (j : Fin C.c) :
    C.boundary p w i ≠ (((C.y j : C.S) : l) : Ω) := by
  classical
  intro h
  have hxy : C.x i = C.y j := Subtype.ext (Subtype.ext h)
  obtain ⟨hreg, _, _, _, _, hspan, hdim⟩ := C.regm
  set z := Fin.append C.x C.y with hz
  have hne : Fin.castAdd C.c i ≠ Fin.natAdd (Desingularization.rationalRank (Desingularization.restrict w l)) j := by
    intro h'
    have := congrArg Fin.val h'
    simp at this
    omega
  have hzz : z (Fin.castAdd C.c i) = z (Fin.natAdd (Desingularization.rationalRank (Desingularization.restrict w l)) j) := by
    simp [hz, Fin.append_left, Fin.append_right, hxy]
  have hcard : (Finset.univ.image z).card < Desingularization.rationalRank (Desingularization.restrict w l) + C.c := by
    have h1 : (Finset.univ.image z).card ≤ (Finset.univ : Finset (Fin (Desingularization.rationalRank (Desingularization.restrict w l) + C.c))).card :=
      Finset.card_image_le
    have h2 : (Finset.univ.image z).card ≠ (Finset.univ : Finset (Fin (Desingularization.rationalRank (Desingularization.restrict w l) + C.c))).card := by
      intro h2
      have hinj := Finset.card_image_iff.mp h2
      exact hne (hinj (Finset.mem_coe.mpr (Finset.mem_univ _)) (Finset.mem_coe.mpr (Finset.mem_univ _)) hzz)
    simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
    omega
  have hset : Set.range z = ((Finset.univ.image z : Finset C.S) : Set C.S) := by simp
  have hle := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.spanFinrank_span_finset_le (Finset.univ.image z)
  rw [← hset, hspan] at hle
  have hsf := hreg.spanFinrank_maximalIdeal
  rw [hdim] at hsf
  have : (IsLocalRing.maximalIdeal C.S).spanFinrank = Desingularization.rationalRank (Desingularization.restrict w l) + C.c := by exact_mod_cast hsf
  omega

theorem boundary_ne_residueCoord (C : CoordinateChart p w κ l) (i : Fin (Desingularization.rationalRank (Desingularization.restrict w l))) (j : Fin C.s) :
    C.boundary p w i ≠ (((C.W j : C.S) : l) : Ω) := by
  classical
  intro h
  have hxW : C.x i = C.W j := Subtype.ext (Subtype.ext h)
  obtain ⟨hreg, _, _, _, hmax, hspan, _⟩ := C.regm
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hxm : C.x i ∈ IsLocalRing.maximalIdeal C.S := by
    rw [← hspan]
    exact Ideal.subset_span ⟨Fin.castAdd C.c i, by simp [Fin.append_left]⟩
  have hlt : Desingularization.restrict w l ((C.x i : C.S) : l) < 1 := (hmax _).mp hxm
  let I0 : Fin C.s → Fin p := fun k => if k = j then ⟨1, hp1⟩ else ⟨0, by omega⟩
  let a : (Fin C.s → Fin p) → C.S := fun I => if I = I0 then 1 else 0
  have hres := C.resInd a ⟨I0, by simp [a]⟩
  have hsum : (∑ I, (∏ k, ((C.W k : C.S) : l) ^ (I k : ℕ)) * ((a I : C.S) : l) ^ p) = ((C.W j : C.S) : l) := by
    rw [Finset.sum_eq_single I0]
    · simp only [a, if_pos rfl]
      rw [Finset.prod_eq_single j]
      · simp [I0]
      · intro k _ hk; simp [I0, hk]
      · simp
    · intro I _ hI; simp [a, hI, (Fact.out : p.Prime).ne_zero]
    · simp
  rw [hsum, ← hxW] at hres
  exact absurd hres (ne_of_lt hlt)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.StepCompletionInclusions

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace StepCompletionInclusions

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem isMonomialInCompletion_of_isMonomialInChart {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) {R : Subring Ω}
    (hC : C.ambientSubring ≤ R) {g : Ω} (hg : IsMonomialInChart p w C g) : IsMonomialInCompletion w R (C.boundary p w) g := by
  obtain ⟨gl, rfl, e, a, hgl⟩ := hg
  have hmem : ∀ s : C.S, (((s : C.S) : l) : Ω) ∈ adicCompletion w R := fun s =>
    AdicCompletionMembership.mem_adicCompletion_of_mem w R (hC (show (((s : C.S) : l) : Ω) ∈ C.ambientSubring from Subalgebra.mem_map.mpr ⟨(s : l), s.2, rfl⟩))
  have he0 : (((e : C.S) : l) : Ω) ≠ 0 := by
    intro h
    have h1 : ((e : C.S) : l) = 0 := by exact_mod_cast h
    have h2 : (e : C.S) = 0 := Subtype.ext h1
    exact e.ne_zero h2
  have hinv : (((e : C.S) : l) : Ω)⁻¹ = ((((e⁻¹ : C.Sˣ) : C.S) : l) : Ω) := by
    have h3 : (((((e⁻¹ : C.Sˣ) : C.S) : l) : Ω)) * (((e : C.S) : l) : Ω) = 1 := by
      have : ((e⁻¹ : C.Sˣ) : C.S) * (e : C.S) = 1 := e.inv_mul
      calc (((((e⁻¹ : C.Sˣ) : C.S) : l) : Ω)) * (((e : C.S) : l) : Ω)
          = (((((e⁻¹ : C.Sˣ) : C.S) * (e : C.S) : C.S) : l) : Ω) := by push_cast; rfl
        _ = 1 := by rw [this]; simp
    exact (eq_inv_of_mul_eq_one_left h3).symm
  refine ⟨(((e : C.S) : l) : Ω), hmem _, he0, by rw [hinv]; exact hmem _, a, ?_⟩
  rw [hgl]; push_cast; rfl

theorem ambientSubring_subset_of_isDenRefinement {κ : Subfield Ω} {l : IntermediateField κ Ω} {C C' : CoordinateChart p w κ l}
    (h : C.IsDenRefinement p w C') : (C.ambientSubring : Set Ω) ⊆ C'.ambientSubring := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hy
  exact Subalgebra.mem_map.mpr ⟨x, h.1 hx, rfl⟩

variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

def StepCompletionInclusions (σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState) : Prop :=
  adicCompletion w σ.centerSubring ⊆ adicCompletion w σ'.centerSubring ∧
      (∀ g : Ω, IsMonomialInChart p w σ.ch g → IsMonomialInCompletion w σ'.centerSubring (σ'.ch.boundary p w) g) ∧
      adicCompletion w rc.Sp.ambientSubring ⊆ adicCompletion w σ'.centerSubring ∧ ∀ g : Ω, IsMonomialInChart p w rc.Sp g → IsMonomialInCompletion w σ'.centerSubring (σ'.ch.boundary p w) g

theorem stepCompletionInclusions_of_refinesMonomially {σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} (rc : StepRecord p w σ.toUniformizationState)
    (hRef : RefinesMonomially p w σ.ch rc.Sp) (hR : adicCompletion w σ.centerSubring ⊆ adicCompletion w σ'.centerSubring) (hSp : adicCompletion w rc.Sp.ambientSubring ⊆ adicCompletion w σ'.centerSubring)
    (hbd : ∀ i, IsMonomialInCompletion w σ'.centerSubring (σ'.ch.boundary p w) (rc.Sp.boundary p w i)) : StepCompletionInclusions σ σ' rc := by
  have hSpM : ∀ g, IsMonomialInChart p w rc.Sp g → IsMonomialInCompletion w σ'.centerSubring (σ'.ch.boundary p w) g := fun g hg =>
    monomialTransfersOfHatSubset Ω w rc.Sp.ambientSubring σ'.centerSubring (rc.Sp.boundary p w) (σ'.ch.boundary p w) hSp hbd g (isMonomialInCompletion_of_isMonomialInChart rc.Sp le_rfl hg)
  have hchR : adicCompletion w σ.ch.ambientSubring ⊆ adicCompletion w σ'.centerSubring :=
    (ClosedBallIdeal.adicCompletion_mono w (fun f hf => MonomialCompletionOfClosure.mem_centerRing_of_mem_ambientSubring hf)).trans hR
  refine ⟨hR, fun g hg => ?_, hSp, hSpM⟩
  exact monomialTransfersOfHatSubset Ω w σ.ch.ambientSubring σ'.centerSubring (σ.ch.boundary p w) (σ'.ch.boundary p w) hchR
    (fun i => hSpM _ ⟨((σ.ch.x i : σ.ch.S) : σ.l), rfl, hRef.1.2.2 i⟩) g (isMonomialInCompletion_of_isMonomialInChart σ.ch le_rfl hg)

theorem centerRing_le_of_chart_subset {σ σ' : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} (hκ : σ'.κ = σ.κ) (hS : (σ.ch.ambientSubring : Set Ω) ⊆ σ'.ch.ambientSubring)
    (hU : σ.U - σ'.U ∈ σ'.ch.ambientSubring) : σ.centerSubring ≤ σ'.centerSubring := by
  set A' := σ'.ch.S.map σ'.l.val ⊔ Algebra.adjoin σ'.κ {σ'.U} with hA'
  have hA'S : ∀ y ∈ σ'.ch.ambientSubring, y ∈ A' := fun y hy => (le_sup_left : σ'.ch.S.map σ'.l.val ≤ A') hy
  have hA'U : σ'.U ∈ A' := (le_sup_right : Algebra.adjoin σ'.κ {σ'.U} ≤ A') (Algebra.subset_adjoin rfl)
  have hκA : ∀ x : Ω, x ∈ σ.κ → x ∈ A' := fun x hx => by
    have hx' : x ∈ σ'.κ := hκ ▸ hx
    exact A'.algebraMap_mem (⟨x, hx'⟩ : σ'.κ)
  let T : Subalgebra σ.κ Ω := { A'.toSubring with algebraMap_mem' := fun x => hκA x x.2 }
  have hUA : σ.U ∈ A' := by
    rw [show σ.U = σ'.U + (σ.U - σ'.U) by ring]; exact A'.add_mem hA'U (hA'S _ hU)
  have hAT : σ.ch.S.map σ.l.val ⊔ Algebra.adjoin σ.κ {σ.U} ≤ T :=
    sup_le (fun y hy => hA'S y (hS hy)) (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hUA))
  unfold UniformizationState.centerSubring
  refine Subring.closure_le.mpr ?_
  rintro f ⟨g, hg, h, hh, hw1, rfl⟩
  exact Subring.subset_closure ⟨g, hAT hg, h, hAT hh, hw1, rfl⟩

theorem stepCompletionInclusions_of_isRecentreStepFull {σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} (rc : StepRecord p w σ.toUniformizationState) (h : IsRecentreStepFull p w σ σ' rc) :
    StepCompletionInclusions σ σ' rc := by
  obtain ⟨_, hRef, hκ, _, _, _, _, _, _, _, hU', hSpS, hc, _, hbd, _⟩ := h
  have hSp' : rc.Sp.ambientSubring ≤ σ'.centerSubring := fun f hf => MonomialCompletionOfClosure.mem_centerRing_of_mem_ambientSubring (hSpS hf)
  have hR : σ.centerSubring ≤ σ'.centerSubring := centerRing_le_of_chart_subset (σ := σ.toUniformizationState) (σ' := σ'.toUniformizationState) hκ
    ((ambientSubring_subset_of_isDenRefinement hRef.1).trans hSpS) (by rw [hU', sub_sub_cancel]; exact hc)
  exact stepCompletionInclusions_of_refinesMonomially rc hRef (ClosedBallIdeal.adicCompletion_mono w hR) (ClosedBallIdeal.adicCompletion_mono w hSp')
    (fun i => isMonomialInCompletion_of_isMonomialInChart σ'.ch (fun f hf => MonomialCompletionOfClosure.mem_centerRing_of_mem_ambientSubring hf) (hbd i))

theorem stepCompletionInclusions_of_isAdjoinRootStep {σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} (rc : StepRecord p w σ.toUniformizationState) (h : IsAdjoinRootStep p w σ σ' rc) :
    StepCompletionInclusions σ σ' rc := by
  obtain ⟨_, hRef, hκ, _, _, _, _, _, _, _, _, _, hU', hSpS, _, _, hbd, _⟩ := h
  have hSp' : rc.Sp.ambientSubring ≤ σ'.centerSubring := fun f hf => MonomialCompletionOfClosure.mem_centerRing_of_mem_ambientSubring (hSpS hf)
  have hR : σ.centerSubring ≤ σ'.centerSubring := centerRing_le_of_chart_subset (σ := σ.toUniformizationState) (σ' := σ'.toUniformizationState) hκ
    ((ambientSubring_subset_of_isDenRefinement hRef.1).trans hSpS) (by rw [hU', sub_self]; exact Subring.zero_mem _)
  exact stepCompletionInclusions_of_refinesMonomially rc hRef (ClosedBallIdeal.adicCompletion_mono w hR) (ClosedBallIdeal.adicCompletion_mono w hSp')
    (fun i => isMonomialInCompletion_of_isMonomialInChart σ'.ch (fun f hf => MonomialCompletionOfClosure.mem_centerRing_of_mem_ambientSubring hf) (hbd i))

end StepCompletionInclusions
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace StepCompletionInclusions

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

def completionSubring (R : Subring Ω) : Subring Ω where
  carrier := adicCompletion w R
  zero_mem' := AdicCompletionMembership.mem_adicCompletion_of_mem w R R.zero_mem
  one_mem' := AdicCompletionMembership.mem_adicCompletion_of_mem w R R.one_mem
  add_mem' := AdicCompletionMembership.add_mem_adicCompletion w R
  neg_mem' := AdicCompletionMembership.neg_mem_adicCompletion w R
  mul_mem' := mul_mem_adicCompletion w R

theorem valuationHasSum_sum_range_of_eventually_zero {a : ℕ → Ω} (K : ℕ) (ha : ∀ j, K ≤ j → a j = 0) : ValuationHasSum w a (∑ j ∈ Finset.range K, a j) := by
  intro ε hε
  refine ⟨K, fun M hM => ?_⟩
  have : ∑ j ∈ Finset.range M, a j = ∑ j ∈ Finset.range K, a j := by
    refine (Finset.sum_subset (Finset.range_subset_range.mpr hM) fun j _ hj => ?_).symm
    exact ha j (by simpa using hj)
  rw [this, sub_self, map_zero]; exact hε

theorem isMonomialInCompletion_mul_unit {R : Subring Ω} {r : ℕ} {x : Fin r → Ω} {m u : Ω} (hm : IsMonomialInCompletion w R x m)
    (hu : u ∈ adicCompletion w R) (hu0 : u ≠ 0) (hui : u⁻¹ ∈ adicCompletion w R) : IsMonomialInCompletion w R x (m * u) := by
  obtain ⟨e, he, he0, hei, a, rfl⟩ := hm
  refine ⟨e * u, mul_mem_adicCompletion w R he hu, mul_ne_zero he0 hu0, ?_, a, by ring⟩
  rw [mul_inv]; exact mul_mem_adicCompletion w R hei hui

end

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem inv_mem_centerRing_of_valuation_eq_one (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) : ∀ x : σ.centerSubring, w (x : Ω) = 1 → (x : Ω)⁻¹ ∈ σ.centerSubring := by
  rintro ⟨x, hx⟩ hx1
  have hx' : x ∈ TriviallyValuedLift.centerSubring (w := w) σ.κ (σ.ch.S.map σ.l.val ⊔ Algebra.adjoin σ.κ {σ.U}) :=
    (Subring.closure_le.mpr (fun y hy => hy)) hx
  obtain ⟨g, hg, h, hh, hw1, rfl⟩ := hx'
  have hh0 : h ≠ 0 := TriviallyValuedLift.ne_zero_of_valuation_eq_one hw1
  have hg1 : w g = 1 := by
    have : w (g / h) = 1 := hx1
    rwa [map_div₀, hw1, div_one] at this
  exact Subring.subset_closure ⟨h, hh, g, hg, hg1, by rw [inv_div]⟩

theorem coe_mem_ambientSubring {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) (x : κ) :
    (x : Ω) ∈ C.ambientSubring :=
  Subalgebra.mem_map.mpr ⟨algebraMap κ l x, C.S.algebraMap_mem x, rfl⟩

theorem centerRing_le_completionSubring {σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} {R' : Subring Ω}
    (hunit : ∀ x : R', w (x : Ω) = 1 → (x : Ω)⁻¹ ∈ R')
    (hS : (σ.ch.ambientSubring : Set Ω) ⊆ adicCompletion w R') (hU : σ.U ∈ adicCompletion w R') : σ.centerSubring ≤ completionSubring w R' := by
  let H := completionSubring w R'
  let T : Subalgebra σ.κ Ω := { H with algebraMap_mem' := fun x => hS (coe_mem_ambientSubring σ.ch x) }
  have hAT : σ.ch.S.map σ.l.val ⊔ Algebra.adjoin σ.κ {σ.U} ≤ T :=
    sup_le (fun y hy => hS hy) (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hU))
  unfold UniformizationState.centerSubring
  refine Subring.closure_le.mpr ?_
  rintro f ⟨g, hg, h, hh, hw1, rfl⟩
  have hgH : g ∈ H := hAT hg
  have hhH : h ∈ adicCompletion w R' := hAT hh
  rw [div_eq_mul_inv]
  exact H.mul_mem hgH (ClosedBallIdeal.inv_mem_adicCompletion w hunit hhH hw1)

def CompletionIdempotent : Prop := ∀ (Ω : Type u) [Field Ω] (w : Valuation Ω ℝ≥0) (R₁ R₂ : Subring Ω),
  (R₁ : Set Ω) ⊆ adicCompletion w R₂ → adicCompletion w R₁ ⊆ adicCompletion w R₂

theorem stepCompletionInclusions_of_isRamifiedStepFull (hHH : CompletionIdempotent.{u}) {σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} (rc : StepRecord p w σ.toUniformizationState)
    (h : IsRamifiedStepFull p w σ σ' rc) (hU : σ.U ∈ adicCompletion w σ'.centerSubring) : StepCompletionInclusions σ σ' rc := by
  obtain ⟨_, _, hSpS, _, _, _, hRef, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    S1, _, _, _, hbd, _⟩ := h
  have hchS : (σ.ch.ambientSubring : Set Ω) ⊆ adicCompletion w σ'.centerSubring := (ambientSubring_subset_of_isDenRefinement hRef.1).trans hSpS
  have hR : σ.centerSubring ≤ completionSubring w σ'.centerSubring := centerRing_le_completionSubring (inv_mem_centerRing_of_valuation_eq_one σ'.toUniformizationState) hchS hU
  exact stepCompletionInclusions_of_refinesMonomially rc hRef (hHH Ω w _ _ hR) (hHH Ω w _ _ hSpS) hbd

end StepCompletionInclusions
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace StepCompletionInclusions

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem completionIdempotent : CompletionIdempotent.{u} := fun _ _ w _ _ h => adicCompletion_subset_of_subset w h

theorem stepCompletionInclusions_of_isExchangeStepFull {σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} (rc : StepRecord p w σ.toUniformizationState)
    (h : IsExchangeStepFull p w σ σ' rc) (hU : σ.U ∈ adicCompletion w σ'.centerSubring) : StepCompletionInclusions σ σ' rc := by
  obtain ⟨_, _, hSpS, hRef, _, _, _, _, _, _, _, _, _, _, hH, hlet⟩ := h
  obtain ⟨_, _, _, hsig, _, _, _, _, _, _, hUt, _, _, _, hmono, _⟩ := hlet
  obtain ⟨H0, _, _, H4, H5, H6, H7⟩ := hH
  have hchS : (σ.ch.ambientSubring : Set Ω) ⊆ adicCompletion w σ'.centerSubring := (ambientSubring_subset_of_isDenRefinement hRef.1).trans hSpS
  have hR : σ.centerSubring ≤ completionSubring w σ'.centerSubring := centerRing_le_completionSubring (inv_mem_centerRing_of_valuation_eq_one σ'.toUniformizationState) hchS hU
  refine stepCompletionInclusions_of_refinesMonomially rc hRef (adicCompletion_subset_of_subset w hR) (adicCompletion_subset_of_subset w hSpS) fun i => ?_
  set t := rc.Sp.boundary p w i with htdef
  have htS : t ∈ rc.Sp.ambientSubring := Subalgebra.mem_map.mpr ⟨((rc.Sp.x i : rc.Sp.S) : σ.l), (rc.Sp.x i).2, rfl⟩
  have htH : t ∈ adicCompletion w rc.Sp.ambientSubring := AdicCompletionMembership.mem_adicCompletion_of_mem _ _ htS
  set tg : rc.Sp.ambientSubring := ⟨t, htS⟩ with htg
  have hmt : IsMonomialInCompletion w σ'.centerSubring (σ'.ch.boundary p w) (rc.sig tg) :=
    isMonomialInCompletion_of_isMonomialInChart σ'.ch (fun f hf => MonomialCompletionOfClosure.mem_centerRing_of_mem_ambientSubring hf) (hmono tg (Or.inl ⟨i, rfl⟩))
  by_cases hwc : t = (rc.wc : Ω)
  · cases hwl : rc.wlog
    · exfalso
      rcases H4 with ⟨h1, _⟩ | ⟨_, ⟨j, hj⟩ | ⟨j, hj⟩⟩
      · rw [hwl] at h1; exact Bool.false_ne_true h1
      · exact boundary_ne_param rc.Sp i j (hwc.trans hj)
      · exact boundary_ne_residueCoord rc.Sp i j (hwc.trans hj)
    · have hD1 : rc.DDw 1 t = t := by rw [hwc, H6, hwl]; rfl
      have hser : ValuationHasSum w (fun j => rc.DDw j t * rc.δ₀ ^ j) (t + t * rc.δ₀) := by
        have := valuationHasSum_sum_range_of_eventually_zero w 2 (a := fun j => rc.DDw j t * rc.δ₀ ^ j) (fun j hj => by
          show rc.DDw j t * rc.δ₀ ^ j = 0
          rw [hwc, H7 j hj, zero_mul])
        simpa [Finset.sum_range_succ, H0 t htH, hD1] using this
      have hsigt : rc.sig tg = t + t * rc.δ₀ := ValuationSummation.valuationHasSum_unique w (hsig tg) hser
      have htw : tg = rc.wc := Subtype.ext hwc
      have hU' : σ'.U = t / rc.sig tg - 1 := by
        have := hUt hwl
        rw [← hwc, ← htw] at this
        exact this
      have hsig0 : rc.sig tg ≠ 0 := by
        intro h0
        have := σ'.hU
        rw [hU', h0, div_zero, zero_sub, Valuation.map_neg, map_one] at this
        exact lt_irrefl _ this
      have ht : t = rc.sig tg * (1 + σ'.U) := by
        rw [hU']; field_simp; ring
      have hu : 1 + σ'.U ∈ σ'.centerSubring := Subring.add_mem _ (Subring.one_mem _) (MonomialCompletionOfClosure.U_mem_centerRing σ'.toUniformizationState)
      have hu1 : w (1 + σ'.U) = 1 := Valuation.map_one_add_of_lt w σ'.hU
      have hu0 : 1 + σ'.U ≠ 0 := fun h0 => by rw [h0, map_zero] at hu1; exact zero_ne_one hu1
      have hui : (1 + σ'.U)⁻¹ ∈ σ'.centerSubring := inv_mem_centerRing_of_valuation_eq_one σ'.toUniformizationState ⟨_, hu⟩ hu1
      rw [ht]
      exact isMonomialInCompletion_mul_unit w hmt (AdicCompletionMembership.mem_adicCompletion_of_mem _ _ hu) hu0 (AdicCompletionMembership.mem_adicCompletion_of_mem _ _ hui)
  · have hser : ValuationHasSum w (fun j => rc.DDw j t * rc.δ₀ ^ j) t := by
      have := valuationHasSum_sum_range_of_eventually_zero w 1 (a := fun j => rc.DDw j t * rc.δ₀ ^ j) (fun j hj => by
        show rc.DDw j t * rc.δ₀ ^ j = 0
        rw [H5 j hj t hwc (Or.inl ⟨i, rfl⟩), zero_mul])
      simpa [H0 t htH] using this
    have : rc.sig tg = t := ValuationSummation.valuationHasSum_unique w (hsig tg) hser
    rw [← this]; exact hmt

end StepCompletionInclusions

variable (p : ℕ) [Fact p.Prime]

def CoordMemNextCompletion : Prop :=
  ForallStateContext.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ σ' : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState),
    (IsRamifiedStepFull p w σ σ' rc ∨ IsExchangeStepFull p w σ σ' rc) → σ.U ∈ adicCompletion w σ'.centerSubring

variable {p}

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.StepCompletionInclusions in
theorem monomialsTransferAlongStep_of_coordMemNextCompletion (hU : CoordMemNextCompletion.{u} p) : MonomialsTransferAlongStep.{u} p := by
  intro Ω _ _ _ w hw κ₀ K₀ n r₀ d₀ ψ hψ hE σ σ' rc hrel
  rcases hrel with h | h | h | h
  · exact stepCompletionInclusions_of_isRecentreStepFull rc h
  · exact stepCompletionInclusions_of_isAdjoinRootStep rc h
  · exact stepCompletionInclusions_of_isRamifiedStepFull completionIdempotent rc h (hU Ω w hw κ₀ K₀ n r₀ d₀ ψ hψ hE σ σ' rc (Or.inl h))
  · exact stepCompletionInclusions_of_isExchangeStepFull rc h (hU Ω w hw κ₀ K₀ n r₀ d₀ ψ hψ hE σ σ' rc (Or.inr h))

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
