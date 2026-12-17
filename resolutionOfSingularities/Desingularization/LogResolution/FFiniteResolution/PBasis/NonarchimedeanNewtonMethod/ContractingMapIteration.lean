import Desingularization.LogResolution.FFiniteResolution.PBasis.NonarchimedeanNewtonMethod.SupValuationClosure
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation

open Desingularization.LogResolution.ThickLocalUniformization

theorem le_of_forall_pos_le_max {a b : ℝ≥0} (h : ∀ η : ℝ≥0, 0 < η → a ≤ max η b) : a ≤ b := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨c, hbc, hca⟩ := exists_between hlt
  have := h c (lt_of_le_of_lt (by positivity) hbc)
  rw [max_eq_left hbc.le] at this
  exact absurd this (not_le.2 hca)

theorem exists_div_two_pow_lt (r η : ℝ≥0) (hη : 0 < η) : ∃ K : ℕ, r / 2 ^ K < η := by
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (r / η) (by norm_num : (1 : ℝ≥0) < 2)
  refine ⟨K, ?_⟩
  rw [div_lt_iff₀ (pow_pos (by norm_num) _)]
  rw [div_lt_iff₀ hη] at hK
  rwa [mul_comm]

theorem eq_zero_of_forall_le_div_two_pow {a r : ℝ≥0} (h : ∀ k : ℕ, a ≤ r / 2 ^ k) : a = 0 := by
  by_contra h0
  obtain ⟨K, hK⟩ := exists_div_two_pow_lt r a (pos_iff_ne_zero.2 h0)
  exact absurd (h K) (not_le.2 hK)

section
variable {E : Type*} [Field E] (w : Valuation E ℝ≥0)

theorem supValuation_zero_le {σ : Type*} [Fintype σ] (c : ℝ≥0) : supValuation w (0 : σ → E) ≤ c := supValuation_le w fun i => by simp

theorem exists_apply_eq_self_mem_closure_of_contracting {σ : Type*} [Fintype σ] (hc : IsCompleteValuation w) (Ψ : (σ → E) → (σ → E)) (x0 X0 : σ → E)
    (r ε : ℝ≥0) (hε : ε ≤ r) (hX0 : supValuation w (X0 - x0) ≤ r)
    (hcon : ∀ X X', supValuation w (X - x0) ≤ r → supValuation w (X' - x0) ≤ r → supValuation w (Ψ X - Ψ X') ≤ supValuation w (X - X') / 2)
    (hfix : supValuation w (Ψ x0 - x0) ≤ ε) (S : Set E) (hS0 : ∀ i, X0 i ∈ S)
    (hSΨ : ∀ X, (∀ i, X i ∈ S) → ∀ i, Ψ X i ∈ S) :
    ∃ X, Ψ X = X ∧ supValuation w (X - x0) ≤ ε ∧ ∀ i, X i ∈ closure w S := by
  set seq : ℕ → σ → E := fun k => Ψ^[k] X0 with hseq
  have hsucc : ∀ k, seq (k + 1) = Ψ (seq k) := fun k => Function.iterate_succ_apply' Ψ k X0
  have h00 : supValuation w (x0 - x0) ≤ r := by rw [sub_self]; exact supValuation_zero_le w r
  have hball : ∀ X, supValuation w (X - x0) ≤ r → supValuation w (Ψ X - x0) ≤ r := fun X hX =>
    (supValuation_sub_le_max w _ (Ψ x0) _).trans (max_le ((hcon X x0 hX h00).trans ((div_le_self (by positivity) (by norm_num)).trans hX))
      (hfix.trans hε))
  have hin : ∀ k, supValuation w (seq k - x0) ≤ r := by
    intro k; induction k with
    | zero => simpa [hseq] using hX0
    | succ k ih => rw [hsucc]; exact hball _ ih
  have hstep : ∀ k, supValuation w (seq (k + 1) - seq k) ≤ r / 2 ^ k := by
    intro k; induction k with
    | zero =>
      simp only [pow_zero, div_one]
      refine (supValuation_sub_le_max w _ x0 _).trans (max_le (hin 1) ?_)
      rw [supValuation_sub_comm]; exact hin 0
    | succ k ih =>
      have h := hcon (seq (k + 1)) (seq k) (hin _) (hin _)
      rw [← hsucc (k + 1), ← hsucc k] at h
      refine h.trans ?_
      rw [pow_succ, ← div_div]
      exact div_le_div_of_nonneg_right ih (by norm_num)
  have hcau : ∀ k l, k ≤ l → supValuation w (seq l - seq k) ≤ r / 2 ^ k := by
    intro k l hkl
    induction l, hkl using Nat.le_induction with
    | base => rw [sub_self]; exact supValuation_zero_le w _
    | succ l hkl ih =>
      refine (supValuation_sub_le_max w _ (seq l) _).trans (max_le ((hstep l).trans ?_) ih)
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos (by norm_num) _) (pow_le_pow_right₀ (by norm_num) hkl)
  have hcoord : ∀ i, ∀ η : ℝ≥0, 0 < η → ∃ N, ∀ m ≥ N, ∀ n ≥ N, w (seq m i - seq n i) < η := by
    intro i η hη
    obtain ⟨K, hK⟩ := exists_div_two_pow_lt r η hη
    refine ⟨K, fun m hm n hn => ?_⟩
    have e : seq m i - seq n i = (seq m i - seq K i) + (seq K i - seq n i) := by ring
    rw [e]
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
    · exact ((le_supValuation w (seq m - seq K) i).trans (hcau K m hm)).trans_lt hK
    · rw [Valuation.map_sub_swap]; exact ((le_supValuation w (seq n - seq K) i).trans (hcau K n hn)).trans_lt hK
  choose X hX using fun i => hc (fun k => seq k i) (hcoord i)
  have hXk : ∀ k, supValuation w (X - seq k) ≤ r / 2 ^ k := by
    intro k
    refine supValuation_le w fun i => le_of_forall_pos_le_max fun η hη => ?_
    obtain ⟨N, hN⟩ := hX i η hη
    have e : X i - seq k i = (X i - seq (max N k) i) + (seq (max N k) i - seq k i) := by ring
    simp only [Pi.sub_apply, e]
    refine (Valuation.map_add _ _ _).trans (max_le_max ?_ ?_)
    · rw [Valuation.map_sub_swap]; exact (hN _ (le_max_left _ _)).le
    · exact (le_supValuation w (seq (max N k) - seq k) i).trans (hcau k _ (le_max_right _ _))
  have hXin : supValuation w (X - x0) ≤ r :=
    (supValuation_sub_le_max w _ (seq 0) _).trans (max_le (by simpa using hXk 0) (hin 0))
  have hfx : Ψ X = X := by
    funext i
    rw [← sub_eq_zero, ← Valuation.zero_iff w]
    apply eq_zero_of_forall_le_div_two_pow (r := r) fun k => ?_
    have e : Ψ X i - X i = (Ψ X i - Ψ (seq k) i) + (seq (k + 1) i - X i) := by rw [hsucc]; ring
    rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · refine (le_supValuation w (Ψ X - Ψ (seq k)) i).trans ((hcon _ _ hXin (hin k)).trans ?_)
      refine (div_le_div_of_nonneg_right (hXk k) (by norm_num)).trans ?_
      exact div_le_self (by positivity) (by norm_num)
    · rw [Valuation.map_sub_swap]
      refine (le_supValuation w (X - seq (k + 1)) i).trans ((hXk (k + 1)).trans ?_)
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos (by norm_num) _) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
  refine ⟨X, hfx, ?_, ?_⟩
  · by_contra hlt
    push_neg at hlt
    have h1 : supValuation w (X - x0) ≤ max (supValuation w (X - x0) / 2) ε := by
      calc supValuation w (X - x0) ≤ max (supValuation w (Ψ X - Ψ x0)) (supValuation w (Ψ x0 - x0)) := by
            conv_lhs => rw [← hfx]
            exact supValuation_sub_le_max w _ _ _
        _ ≤ max (supValuation w (X - x0) / 2) ε := max_le_max (hcon _ _ hXin h00) hfix
    rcases le_max_iff.1 h1 with h | h
    · have hpos : 0 < supValuation w (X - x0) := lt_of_le_of_lt (by positivity) hlt
      have : supValuation w (X - x0) / 2 < supValuation w (X - x0) := NNReal.half_lt_self hpos.ne'
      exact absurd h (not_le.2 this)
    · exact absurd h (not_le.2 hlt)
  · intro i
    have hS : ∀ k, ∀ j, seq k j ∈ S := by
      intro k; induction k with
      | zero => simpa [hseq] using hS0
      | succ k ih => rw [hsucc]; exact hSΨ _ ih
    refine (mem_closure_iff w).2 fun η hη => ?_
    obtain ⟨K, hK⟩ := exists_div_two_pow_lt r η hη
    exact ⟨seq K i, hS K i, ((le_supValuation w (X - seq K) i).trans (hXk K)).trans_lt hK⟩

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation
