import Mathlib
open Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TiltAlgClosed

theorem coeff_lt_of_roots_large {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (c : Ω) (hc : c ≠ 0)
    (s : Multiset Ω) (hs : ∀ β ∈ s, 1 < w β) :
    ∀ n, 1 ≤ n → w ((C c * (s.map (fun a => X - C a)).prod).coeff n)
      < w ((C c * (s.map (fun a => X - C a)).prod).coeff 0) := by
  induction s using Multiset.induction_on with
  | empty =>
    intro n hn
    have hn0 : n ≠ 0 := by omega
    simp [coeff_C, hn0, pos_iff_ne_zero, hc]
  | cons β s ih =>
    intro n hn
    have ih' := ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb))
    have hβ := hs β (Multiset.mem_cons_self _ _)
    set P := C c * (s.map (fun a => X - C a)).prod with hP
    have e : C c * ((β ::ₘ s).map (fun a => X - C a)).prod = P * (X - C β) := by
      rw [Multiset.map_cons, Multiset.prod_cons]; ring
    rw [e]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [coeff_mul_X_sub_C, mul_coeff_zero]
    have h0 : (X - C β : Polynomial Ω).coeff 0 = -β := by simp
    rw [h0, mul_neg, Valuation.map_neg, map_mul]
    have hpos : 0 < w (P.coeff 0) := lt_of_le_of_lt zero_le (ih' 1 le_rfl)
    have h1 : w (P.coeff k) < w (P.coeff 0) * w β := by
      have h3 : w (P.coeff k) ≤ w (P.coeff 0) := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · exact le_rfl
        · exact (ih' k hk).le
      calc w (P.coeff k) ≤ w (P.coeff 0) := h3
        _ = w (P.coeff 0) * 1 := (mul_one _).symm
        _ < w (P.coeff 0) * w β := mul_lt_mul_of_pos_left hβ hpos
    have h2 : w (P.coeff (k + 1) * β) < w (P.coeff 0) * w β := by
      rw [map_mul]
      exact mul_lt_mul_of_pos_right (ih' (k + 1) (by omega)) (lt_trans zero_lt_one hβ)
    exact lt_of_le_of_lt (w.map_sub _ _) (max_lt h1 h2)

theorem exists_small_root {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0) (T : Polynomial Ω)
    (m : ℕ) (hm : 1 ≤ m) (h0 : T.coeff 0 ≠ 0) (hle : w (T.coeff 0) ≤ w (T.coeff m)) :
    ∃ β, w β ≤ 1 ∧ T.eval β = 0 := by
  by_contra hcon
  push Not at hcon
  have hT : T ≠ 0 := fun h => h0 (by simp [h])
  have hs := (IsAlgClosed.splits T).eq_prod_roots
  have h1 := coeff_lt_of_roots_large w T.leadingCoeff (leadingCoeff_ne_zero.2 hT) T.roots
    (fun β hβ => by
      by_contra h
      exact hcon β (not_lt.1 h) ((mem_roots hT).1 hβ)) m hm
  rw [← hs] at h1
  exact absurd hle (not_le.2 h1)

theorem exists_scale {F : Type u} [Field F] (v : Valuation F ℝ≥0)
    (hroot : ∀ d : ℕ, 1 ≤ d → ∀ x : F, ∃ γ : F, v γ ^ d = v x)
    (c : ℕ → F) (d : ℕ) (hd : 1 ≤ d) (hcd : c d = 1) (hc : ∀ n, d < n → c n = 0) :
    ∃ γ : F, v γ ^ d ≤ v (c 0) ∧ (∀ n, v (c n) * v γ ^ n ≤ v (c 0)) ∧
      ∃ m, 1 ≤ m ∧ v (c m) * v γ ^ m = v (c 0) := by
  classical
  have hex : ∀ n : ℕ, ∃ γ : F, 1 ≤ n → v γ ^ n = v (c 0 / c n) := fun n => by
    by_cases hn : 1 ≤ n
    · obtain ⟨γ, hγ⟩ := hroot n hn (c 0 / c n)
      exact ⟨γ, fun _ => hγ⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose g hg using hex
  let I := (Finset.Icc 1 d).filter (fun n => c n ≠ 0)
  have hI : ∀ n, n ∈ I ↔ (1 ≤ n ∧ n ≤ d) ∧ c n ≠ 0 := fun n => by simp [I]
  have hdI : d ∈ I := (hI d).2 ⟨⟨hd, le_rfl⟩, by rw [hcd]; exact one_ne_zero⟩
  obtain ⟨m, hmI, hmin⟩ := Finset.exists_min_image I (fun n => v (g n)) ⟨d, hdI⟩
  have key : ∀ n ∈ I, v (c n) * v (g n) ^ n = v (c 0) := fun n hn => by
    obtain ⟨⟨h1, _⟩, h3⟩ := (hI n).1 hn
    rw [hg n h1, ← map_mul, mul_div_cancel₀ _ h3]
  refine ⟨g m, ?_, ?_, m, ((hI m).1 hmI).1.1, key m hmI⟩
  · calc v (g m) ^ d ≤ v (g d) ^ d := pow_le_pow_left' (hmin d hdI) d
      _ = v (c 0) := by simpa [hcd] using key d hdI
  · intro n
    by_cases hn : n ∈ I
    · calc v (c n) * v (g m) ^ n ≤ v (c n) * v (g n) ^ n :=
          mul_le_mul' le_rfl (pow_le_pow_left' (hmin n hn) n)
        _ = v (c 0) := key n hn
    · by_cases hcn : c n = 0
      · simp [hcn]
      · have hnd : n ≤ d := by
          by_contra h
          exact hcn (hc n (not_le.1 h))
        have hn0 : n = 0 := by
          by_contra h
          exact hn ((hI n).2 ⟨⟨Nat.one_le_iff_ne_zero.2 h, hnd⟩, hcn⟩)
        subst hn0
        simp

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TiltAlgClosed
