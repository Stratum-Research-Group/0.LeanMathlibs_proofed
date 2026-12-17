import Desingularization.LogResolution.AbhyankarInequality.HasseDerivativeValuation
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.ArtinSchreierApproximation
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
variable (w : Valuation Ω ℝ≥0)

noncomputable def reducedPolynomialAt {C : IntermediateField k Ω} (N : ℕ) (b : ℕ → C → C) (c : C) : Polynomial C :=
  ∑ i ∈ Finset.range (N + 1), Polynomial.C (b i c) * (X - Polynomial.C c) ^ i

theorem reducedPolynomialAt_hasseDeriv_eval {C : IntermediateField k Ω} (N n : ℕ) (b : ℕ → C → C) (c c' : C) :
    (((hasseDeriv n (reducedPolynomialAt N b c)).eval c' : C) : Ω) =
      ∑ i ∈ Finset.range (N + 1), (b i c : Ω) * (((c' : Ω) - c) ^ (i - n) * (i.choose n : Ω)) := by
  rw [reducedPolynomialAt, hasseDeriv_sum_mul_X_sub_C_pow_eval]
  push_cast
  rfl

theorem exists_dominant_linear_coeff_reducedPolynomialAt (p : ℕ) [Fact p.Prime] [CharP k p] (hw : IsTrivialOn k Ω w) (C : IntermediateField k Ω) (T : Ω)
    (ρ : ℝ≥0) (hρ : 0 < ρ) (hT1 : ∀ s, ρ < s → ∃ c ∈ C, w (T - c) < s)
    (hfar : ∀ c ∈ C, ρ < w (T - c)) (N J : ℕ) (b : ℕ → C → C)
    (hvan : ∀ i c, (p ∣ i ∨ N < i) → b i c = 0) (s₀ : ℝ≥0) (hs₀ : ρ < s₀)
    (hconst : ∀ i (c c' : C), w (T - c) < s₀ → w (T - c') < s₀ → w (b i c : Ω) = w (b i c'))
    (hsum : ∀ c c' : C, ∃ r : ℕ → C, b 1 c' = ∑ j ∈ Finset.range (J + 1), r j ∧
      ∀ j, r j ^ p ^ j = (hasseDeriv (p ^ j) (reducedPolynomialAt N b c)).eval c')
    (hnot : ∀ c : C, w (T - c) < s₀ → 1 ≤ w (∑ i ∈ Finset.range (N + 1), (b i c : Ω) * (T - c) ^ i)) :
    ∃ c : C, w (T - c) < s₀ ∧ 1 ≤ w (b 1 c : Ω) * ρ ∧
      w (∑ i ∈ Finset.range (N + 1), (b i c : Ω) * (T - c) ^ i - (b 1 c : Ω) * (T - c)) <
        w (b 1 c : Ω) * ρ := by
  classical
  have hp := (Fact.out : p.Prime)
  obtain ⟨c₀, hc₀C, hc₀⟩ := hT1 s₀ hs₀
  set β : ℕ → ℝ≥0 := fun i => w (b i ⟨c₀, hc₀C⟩ : Ω) with hβdef
  have hβ : ∀ i (c : C), w (T - c) < s₀ → w (b i c : Ω) = β i :=
    fun i c hc => hconst i c ⟨c₀, hc₀C⟩ hc hc₀
  set S := Finset.range (N + 1) with hSdef
  have hb0 : ∀ c, b 0 c = 0 := fun c => hvan 0 c (Or.inl (dvd_zero p))
  have hfar' : ∀ c : C, ρ < w (T - c) := fun c => hfar c c.2
  have hpick : ∀ s, ρ < s → ∃ c : C, w (T - c) < s := fun s hs => by
    obtain ⟨c, hc, h⟩ := hT1 s hs; exact ⟨⟨c, hc⟩, h⟩
  by_cases hA : ∀ i ∈ S, β i * ρ ^ i < 1
  · exfalso
    obtain ⟨s₁, hs₁, hper⟩ := exists_gt_forall_mul_pow_lt ρ 1 S β hA
    obtain ⟨c, hc⟩ := hpick (min s₀ s₁) (lt_min hs₀ hs₁)
    have hcs₀ : w (T - c) < s₀ := hc.trans_le (min_le_left _ _)
    refine absurd (hnot c hcs₀) (not_le.2 (w.map_sum_lt' one_pos fun i hi => ?_))
    rw [map_mul, map_pow, hβ i c hcs₀]
    exact hper _ (hfar' c).le (hc.trans_le (min_le_right _ _)) i hi
  push Not at hA
  obtain ⟨i₁, hi₁S, hi₁⟩ := hA
  obtain ⟨m, hmS, hle, hgt⟩ := exists_argmax_forall_gt_lt S (fun i => β i * ρ ^ i) ⟨i₁, hi₁S⟩
  have h1m : 1 ≤ β m * ρ ^ m := hi₁.trans (hle i₁ hi₁S)
  have hβm : 0 < β m := by
    rcases eq_or_lt_of_le (zero_le : 0 ≤ β m) with h | h
    · rw [← h, zero_mul] at h1m; exact absurd h1m (by norm_num)
    · exact h
  have hpm : ¬ p ∣ m := fun h => by
    have : β m = 0 := by
      show w (b m ⟨c₀, hc₀C⟩ : Ω) = 0
      rw [hvan m _ (Or.inl h)]; simp
    exact absurd this hβm.ne'
  have hm0 : m ≠ 0 := fun h => hpm (h ▸ dvd_zero p)
  have hmN : m ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hmS)
  have hm1 : m = 1 := by
    by_contra hm1
    have hm2 : 2 ≤ m := by omega
    obtain ⟨s₁, hs₁, hper⟩ := exists_gt_forall_mul_pow_lt ρ (β m * ρ ^ m) (S.filter (m < ·)) β
      (fun i hi => by rw [Finset.mem_filter] at hi; exact hgt i hi.1 hi.2)
    have hdom : ∀ s, ρ < s → s < s₁ → ∀ i ∈ S, i ≠ m → β i * s ^ i < β m * s ^ m := by
      intro s hs hs1 i hi him
      rcases lt_or_gt_of_ne him with h | h
      · exact mul_pow_lt_mul_pow_of_lt_of_le hρ hs h (hle i hi) hβm
      · refine (hper s hs.le hs1 i (Finset.mem_filter.2 ⟨hi, h⟩)).trans_le ?_
        gcongr
    obtain ⟨c, hc⟩ := hpick (min s₀ s₁) (lt_min hs₀ hs₁)
    have hs : ρ < w (T - c) := hfar' c
    have hs0 : 0 < w (T - c) := hρ.trans hs
    have hcs₀ : w (T - c) < s₀ := hc.trans_le (min_le_left _ _)
    have hcs₁ : w (T - c) < s₁ := hc.trans_le (min_le_right _ _)
    obtain ⟨c', hc'⟩ := hpick (w (T - c)) hs
    have hd : w ((c' : Ω) - c) = w (T - c) := by
      have : (c' : Ω) - c = (T - c) - (T - c') := by ring
      rw [this, Valuation.map_sub_eq_of_lt_left _ hc']
    obtain ⟨r, hr1, hrj⟩ := hsum c c'
    have hbb : ∀ i ∈ S, w (b i c : Ω) = β i := fun i _ => hβ i c hcs₀
    have hdomc := hdom _ hs hcs₁
    have hA1 : 1 < β m * w (T - c) ^ m :=
      h1m.trans_lt (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs zero_le hm0) hβm)
    have e2 : β m * w (T - c) ^ m = β m * w (T - c) ^ (m - 1) * w (T - c) := by
      rw [mul_assoc, ← pow_succ]; congr 2; omega
    have hr0 : w (r 0 : Ω) = β m * w (T - c) ^ (m - 1) := by
      have e := congrArg (fun x : C => (x : Ω)) (hrj 0)
      simp only [pow_zero, pow_one] at e
      rw [e, reducedPolynomialAt_hasseDeriv_eval]
      exact valuation_hasseDeriv_one_sum_eq w p hw S (fun i => (b i c : Ω)) _ β _ m hmS hpm hm0 hbb hd hs0 hβm hdomc
        (by simp [hb0])
    have hrj' : ∀ j ∈ Finset.range (J + 1), j ≠ 0 → w (r j : Ω) < β m * w (T - c) ^ (m - 1) := by
      intro j _ hj
      have hn : 2 ≤ p ^ j := (hp.two_le).trans (by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos (Nat.one_le_iff_ne_zero.2 hj))
      have e := congrArg (fun x : C => (x : Ω)) (hrj j)
      have hb : w ((((hasseDeriv (p ^ j) (reducedPolynomialAt N b c)).eval c' : C) : Ω)) * w (T - c) ^ (p ^ j) ≤
          β m * w (T - c) ^ m := by
        rw [reducedPolynomialAt_hasseDeriv_eval]
        exact valuation_hasseDeriv_sum_mul_pow_le w S (fun i => (b i c : Ω)) _ β _ _ (p ^ j) hbb hd hs0
          (fun i hi => by
            rcases eq_or_ne i m with rfl | h
            · exact le_rfl
            · exact (hdomc i hi h).le)
      rw [← e] at hb
      push_cast at hb
      rw [map_pow, ← mul_pow] at hb
      have := mul_lt_of_pow_le hA1 hn hb
      rw [e2] at this
      exact lt_of_mul_lt_mul_right this zero_le
    have hb1 : w (b 1 c' : Ω) = β m * w (T - c) ^ (m - 1) := by
      rw [hr1]; push_cast
      rw [valuation_sum_eq_of_forall_ne_lt w _ _ (Finset.mem_range.2 (Nat.succ_pos J)), hr0]
      intro j hj hj0
      rw [hr0]; exact hrj' j hj hj0
    rw [hβ 1 c' (hc'.trans hcs₀)] at hb1
    have h1S : 1 ∈ S := Finset.mem_range.2 (by omega)
    have := hdomc 1 h1S (Ne.symm hm1)
    rw [pow_one, e2, hb1] at this
    exact lt_irrefl _ this
  subst hm1
  obtain ⟨s₁, hs₁, hper⟩ := exists_gt_forall_mul_pow_lt ρ (β 1 * ρ ^ 1) (S.filter (1 < ·)) β
    (fun i hi => by rw [Finset.mem_filter] at hi; exact hgt i hi.1 hi.2)
  obtain ⟨c, hc⟩ := hpick (min s₀ s₁) (lt_min hs₀ hs₁)
  have hcs₀ : w (T - c) < s₀ := hc.trans_le (min_le_left _ _)
  have hcs₁ : w (T - c) < s₁ := hc.trans_le (min_le_right _ _)
  have hb1 : w (b 1 c : Ω) = β 1 := hβ 1 c hcs₀
  refine ⟨c, hcs₀, by rw [hb1, ← pow_one ρ]; exact h1m, ?_⟩
  have hpos : 0 < w (b 1 c : Ω) * ρ := by
    rw [hb1, ← pow_one ρ]; exact lt_of_lt_of_le one_pos h1m
  have e : ∑ i ∈ S, (b i c : Ω) * (T - c) ^ i - (b 1 c : Ω) * (T - c) =
      ∑ i ∈ S.erase 1, (b i c : Ω) * (T - c) ^ i := by
    rw [Finset.sum_erase_eq_sub hmS, pow_one]
  rw [e]
  refine w.map_sum_lt' hpos fun i hi => ?_
  have hi1 := Finset.ne_of_mem_erase hi
  have hiS := Finset.mem_of_mem_erase hi
  rcases Nat.lt_or_ge i 2 with h | h
  · have : i = 0 := by omega
    subst this; rw [hb0, ZeroMemClass.coe_zero, zero_mul, map_zero]; exact hpos
  · rw [map_mul, map_pow, hβ i c hcs₀, hb1, ← pow_one ρ]
    exact hper _ (hfar' c).le hcs₁ i (Finset.mem_filter.2 ⟨hiS, by omega⟩)

end Desingularization.LogResolution.Henselization.ArtinSchreierApproximation
