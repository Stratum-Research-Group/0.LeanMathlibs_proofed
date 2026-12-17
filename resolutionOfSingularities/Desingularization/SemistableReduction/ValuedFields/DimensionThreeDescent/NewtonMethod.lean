import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.PolynomialLipschitz
open Polynomial Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.UnramifiedExtension

variable {K : Type u} [NormedField K] [IsUltrametricDist K]

noncomputable def natSequence (f : K[X]) (a : K) : ℕ → K
  | 0 => a
  | n + 1 => natSequence f a n - f.eval (natSequence f a n) / f.derivative.eval (natSequence f a n)

theorem natSequence_norm_bounds (f : K[X]) (hf : ∀ i, ‖f.coeff i‖ ≤ 1) (a : K) (ha : ‖a‖ ≤ 1)
    (h : ‖f.eval a‖ < ‖f.derivative.eval a‖ ^ 2) (n : ℕ) :
    ‖natSequence f a n‖ ≤ 1 ∧ ‖f.derivative.eval (natSequence f a n)‖ = ‖f.derivative.eval a‖ ∧
    ‖f.eval (natSequence f a n)‖ ≤ ‖f.eval a‖ * (‖f.eval a‖ / ‖f.derivative.eval a‖ ^ 2) ^ n ∧
    ‖natSequence f a n - a‖ ≤ ‖f.eval a‖ / ‖f.derivative.eval a‖ := by
  set d := ‖f.derivative.eval a‖ with hd
  set e := ‖f.eval a‖ with he
  have e0 : 0 ≤ e := norm_nonneg _
  have d0 : 0 < d := by
    by_contra hc; push Not at hc
    have h0 : d = 0 := le_antisymm hc (norm_nonneg _)
    rw [h0] at h; norm_num at h; linarith
  have d1 : d ≤ 1 := norm_eval_derivative_le_one f hf ha
  have t0 : 0 ≤ e / d ^ 2 := by positivity
  have t1 : e / d ^ 2 < 1 := by rw [div_lt_one (by positivity)]; exact h
  have ed : e / d < d := by
    rw [div_lt_iff₀ d0]; nlinarith
  induction n with
  | zero =>
    refine ⟨ha, rfl, by simp only [natSequence, pow_zero, mul_one]; exact he.symm.le, ?_⟩
    simp only [natSequence, sub_self, norm_zero]; exact div_nonneg e0 d0.le
  | succ n ih =>
    obtain ⟨hx1, hx2, hx3, hx4⟩ := ih
    set x := natSequence f a n with hxdef
    have fx0 : f.derivative.eval x ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hx2; linarith
    set δ := -(f.eval x / f.derivative.eval x) with hδ
    have hs : natSequence f a (n + 1) = x + δ := by simp [natSequence, hxdef, hδ, sub_eq_add_neg]
    have tn : (e / d ^ 2) ^ n ≤ 1 := pow_le_one₀ t0 t1.le
    have hδn : ‖δ‖ = ‖f.eval x‖ / d := by rw [hδ, norm_neg, norm_div, hx2]
    have hδe : ‖δ‖ ≤ e / d := by
      rw [hδn]; gcongr
      calc ‖f.eval x‖ ≤ e * (e / d ^ 2) ^ n := hx3
        _ ≤ e * 1 := by gcongr
        _ = e := mul_one e
    have hδd : ‖δ‖ < d := lt_of_le_of_lt hδe ed
    have hδ1 : ‖δ‖ ≤ 1 := (hδd.le).trans d1
    rw [hs]
    refine ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx1 hδ1), ?_, ?_, ?_⟩
    · have := eval_derivative_lipschitz f hf ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx1 hδ1)) hx1
      rw [add_sub_cancel_left] at this
      rw [← hx2]
      exact norm_eq_of_norm_sub_lt (lt_of_le_of_lt this (by rw [hx2]; exact hδd))
    · have ht := eval_add_taylor_order_two f hf hx1 hδ1
      have e1 : f.eval x + f.derivative.eval x * δ = 0 := by
        have hh : f.derivative.eval x * (f.eval x / f.derivative.eval x) = f.eval x := by
          field_simp
        rw [hδ, mul_neg, hh]; ring
      have e2 : f.eval (x + δ) - f.eval x - f.derivative.eval x * δ = f.eval (x + δ) := by
        linear_combination -e1
      rw [e2] at ht
      refine ht.trans ?_
      rw [hδn, div_pow]
      calc ‖f.eval x‖ ^ 2 / d ^ 2 = ‖f.eval x‖ * (‖f.eval x‖ / d ^ 2) := by ring
        _ ≤ (e * (e / d ^ 2) ^ n) * (e / d ^ 2) := by
          have hfx : ‖f.eval x‖ ≤ e := hx3.trans (by nlinarith [mul_le_mul_of_nonneg_left tn e0])
          apply mul_le_mul hx3 (by gcongr) (by positivity) (by positivity)
        _ = e * (e / d ^ 2) ^ (n + 1) := by ring
    · have e3 : x + δ - a = (x - a) + δ := by ring
      rw [e3]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx4 hδe)

theorem eval_sub_eval_mem (S : Subfield K) (f : K[X]) (hfS : ∀ i, f.coeff i ∈ S) {x : K} (hx : x ∈ S) :
    f.eval x ∈ S := by
  rw [Polynomial.eval_eq_sum_range]
  exact S.sum_mem fun i _ => S.mul_mem (hfS i) (S.pow_mem hx i)

theorem derivative_coeff_mem (S : Subfield K) (f : K[X]) (hfS : ∀ i, f.coeff i ∈ S) (i : ℕ) :
    f.derivative.coeff i ∈ S := by
  rw [Polynomial.coeff_derivative]
  exact S.mul_mem (hfS _) (S.add_mem (natCast_mem S _) S.one_mem)

theorem natSequence_mem (S : Subfield K) (f : K[X]) (hfS : ∀ i, f.coeff i ∈ S) {a : K} (ha : a ∈ S)
    (n : ℕ) : natSequence f a n ∈ S := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    exact S.sub_mem ih
      (S.div_mem (eval_sub_eval_mem S f hfS ih) (eval_sub_eval_mem S _ (derivative_coeff_mem S f hfS) ih))

theorem exists_root_newton [CompleteSpace K] (S : Subfield K) (hS : IsClosed (S : Set K)) (f : K[X])
    (hf : ∀ i, ‖f.coeff i‖ ≤ 1) (hfS : ∀ i, f.coeff i ∈ S) (a : K) (ha : ‖a‖ ≤ 1) (haS : a ∈ S)
    (h : ‖f.eval a‖ < ‖f.derivative.eval a‖ ^ 2) :
    ∃ b ∈ S, f.eval b = 0 ∧ ‖b - a‖ < ‖f.derivative.eval a‖ ∧
      ‖f.derivative.eval b‖ = ‖f.derivative.eval a‖ ∧ ‖b‖ ≤ 1 := by
  set d := ‖f.derivative.eval a‖ with hd
  set e := ‖f.eval a‖ with he
  have e0 : 0 ≤ e := norm_nonneg _
  have d0 : 0 < d := by
    by_contra hc; push Not at hc
    have h0 : d = 0 := le_antisymm hc (norm_nonneg _)
    rw [h0] at h; norm_num at h; linarith
  have d1 : d ≤ 1 := norm_eval_derivative_le_one f hf ha
  have t0 : 0 ≤ e / d ^ 2 := by positivity
  have t1 : e / d ^ 2 < 1 := by rw [div_lt_one (by positivity)]; exact h
  have ed : e / d < d := by
    rw [div_lt_iff₀ d0]; nlinarith
  have H := natSequence_norm_bounds f hf a ha h
  have hstep : ∀ n, dist (natSequence f a n) (natSequence f a (n + 1)) ≤ (e / d) * (e / d ^ 2) ^ n := by
    intro n
    obtain ⟨-, h2, h3, -⟩ := H n
    rw [dist_eq_norm]
    have : natSequence f a n - natSequence f a (n + 1) =
        f.eval (natSequence f a n) / f.derivative.eval (natSequence f a n) := by simp [natSequence]
    rw [this, norm_div, h2]
    calc ‖f.eval (natSequence f a n)‖ / d ≤ (e * (e / d ^ 2) ^ n) / d := by gcongr
      _ = _ := by ring
  have hc : CauchySeq (natSequence f a) := cauchySeq_of_le_geometric _ _ t1 hstep
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hc
  have hbS : b ∈ S :=
    hS.mem_of_tendsto hb (Eventually.of_forall fun n => natSequence_mem S f hfS haS n)
  have hba : ‖b - a‖ ≤ e / d := by
    have h1 : Tendsto (fun n => ‖natSequence f a n - a‖) atTop (𝓝 ‖b - a‖) := (hb.sub_const a).norm
    exact le_of_tendsto' h1 fun n => (H n).2.2.2
  have hb1 : ‖b‖ ≤ 1 := by
    have e4 : b = (b - a) + a := by ring
    rw [e4]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hba.trans (ed.le.trans d1)) ha)
  refine ⟨b, hbS, ?_, lt_of_le_of_lt hba ed, ?_, hb1⟩
  · have h1 : Tendsto (fun n => f.eval (natSequence f a n)) atTop (𝓝 (f.eval b)) :=
      (f.continuous.tendsto b).comp hb
    have h2 : Tendsto (fun n => f.eval (natSequence f a n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => (H n).2.2.1) ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one t0 t1).const_mul e
    exact tendsto_nhds_unique h1 h2
  · have := eval_derivative_lipschitz f hf hb1 ha
    exact norm_eq_of_norm_sub_lt (lt_of_le_of_lt this (lt_of_le_of_lt hba ed))

theorem newton_root_unique (f : K[X]) (hf : ∀ i, ‖f.coeff i‖ ≤ 1) {a b b' : K} (ha : ‖a‖ ≤ 1)
    (hb : f.eval b = 0) (hb' : f.eval b' = 0) (h1 : ‖b - a‖ < ‖f.derivative.eval a‖)
    (h2 : ‖b' - a‖ < ‖f.derivative.eval a‖) : b = b' := by
  set d := ‖f.derivative.eval a‖ with hd
  have d1 : d ≤ 1 := norm_eval_derivative_le_one f hf ha
  have nb : ∀ c : K, ‖c - a‖ < d → ‖c‖ ≤ 1 := fun c hc => by
    have e4 : c = (c - a) + a := by ring
    rw [e4]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hc.le.trans d1) ha)
  have hb1 := nb b h1
  have hb1' := nb b' h2
  have hfb : ‖f.derivative.eval b‖ = d := by
    have := eval_derivative_lipschitz f hf hb1 ha
    exact norm_eq_of_norm_sub_lt (lt_of_le_of_lt this h1)
  by_contra hne
  set δ := b' - b with hδ
  have hδ0 : δ ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hδd : ‖δ‖ < d := by
    have e5 : δ = (b' - a) + -(b - a) := by ring
    rw [e5]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h2 ?_)
    rw [norm_neg]; exact h1
  have hδ1 : ‖δ‖ ≤ 1 := hδd.le.trans d1
  have ht := eval_add_taylor_order_two f hf hb1 hδ1
  rw [show b + δ = b' by ring, hb', hb] at ht
  simp only [sub_zero, zero_sub, norm_neg, norm_mul, hfb] at ht
  have hp : 0 < ‖δ‖ := norm_pos_iff.2 hδ0
  nlinarith

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.UnramifiedExtension
