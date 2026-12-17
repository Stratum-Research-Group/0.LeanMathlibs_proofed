import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CompletedAlgebraicClosure
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CompletedAlgebraicClosure

open NNReal

universe u

variable {F : Type u} [NormedField F] [IsUltrametricDist F]

def closedUnitBall (F : Type u) [NormedField F] [IsUltrametricDist F] : Subring F where
  carrier := {z | ‖z‖ ≤ 1}
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by simpa using ha

theorem mem_closedUnitBall {z : F} : z ∈ closedUnitBall F ↔ ‖z‖ ≤ 1 := Iff.rfl

theorem mem_span_singleton_pow_iff_norm_le (ϖ : closedUnitBall F) (h0 : ϖ ≠ 0) (x : closedUnitBall F) (n : ℕ) :
    x ∈ Ideal.span {ϖ} ^ n ↔ ‖(x : F)‖ ≤ ‖(ϖ : F)‖ ^ n := by
  have h0' : (ϖ : F) ≠ 0 := fun e => h0 (Subtype.ext e)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    simp only [Subring.coe_mul, Subring.coe_pow, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) c.2
  · intro h
    have hp : (0 : ℝ) < ‖(ϖ : F)‖ ^ n := pow_pos (norm_pos_iff.2 h0') n
    have hc : (x : F) / (ϖ : F) ^ n ∈ closedUnitBall F := by
      rw [mem_closedUnitBall, norm_div, norm_pow]
      exact (div_le_one hp).2 h
    refine ⟨⟨_, hc⟩, Subtype.ext ?_⟩
    simp only [Subring.coe_mul, Subring.coe_pow]
    field_simp

theorem isAdicComplete_closedUnitBall [CompleteSpace F] (ϖ : closedUnitBall F) (h0 : ϖ ≠ 0) (h1 : ‖(ϖ : F)‖ < 1) :
    IsAdicComplete (Ideal.span {ϖ}) (closedUnitBall F) := by
  have hpow : Filter.Tendsto (fun n : ℕ => ‖(ϖ : F)‖ ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h1
  have key : ∀ (x y : closedUnitBall F) n,
      x ≡ y [SMOD (Ideal.span {ϖ} ^ n • ⊤ : Submodule (closedUnitBall F) (closedUnitBall F))] ↔
      ‖(x : F) - y‖ ≤ ‖(ϖ : F)‖ ^ n := fun x y n => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, mem_span_singleton_pow_iff_norm_le ϖ h0]
    simp
  refine { haus' := fun x hx => ?_, prec' := fun f hf => ?_ }
  · refine Subtype.ext (norm_le_zero_iff.1 (ge_of_tendsto' hpow fun n => ?_))
    simpa using (key x 0 n).1 (hx n)
  · have hf' : ∀ {a b : ℕ}, a ≤ b → ‖(f a : F) - f b‖ ≤ ‖(ϖ : F)‖ ^ a :=
      fun hab => (key _ _ _).1 (hf hab)
    have hC : CauchySeq fun n => (f n : F) := by
      refine cauchySeq_of_le_geometric (‖(ϖ : F)‖) 1 h1 fun n => ?_
      rw [dist_eq_norm, one_mul]
      exact hf' (Nat.le_succ n)
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hC
    have hb : ∀ a, ‖(f a : F) - L‖ ≤ ‖(ϖ : F)‖ ^ a := fun a => by
      have ht : Filter.Tendsto (fun n => ‖(f a : F) - f n‖) Filter.atTop
          (nhds ‖(f a : F) - L‖) :=
        (tendsto_const_nhds.sub hL).norm
      exact le_of_tendsto ht (Filter.eventually_atTop.2 ⟨a, fun b hb => hf' hb⟩)
    have hLb : L ∈ closedUnitBall F := by
      have h3 := IsUltrametricDist.norm_add_le_max ((f 0 : F)) (L - f 0)
      simp only [add_sub_cancel] at h3
      refine h3.trans (max_le (f 0).2 ?_)
      rw [norm_sub_rev]
      simpa using hb 0
    exact ⟨⟨L, hLb⟩, fun n => (key _ _ _).2 (hb n)⟩

theorem exists_compatible_pow_roots_norm_le_one {K : Type*} [NormedField K] [IsAlgClosed K] (p : ℕ) (hp : 0 < p) (x : K)
    (hx : ‖x‖ ≤ 1) : ∃ s : ℕ → K, s 0 = x ∧ (∀ k, s (k + 1) ^ p = s k) ∧ ∀ k, ‖s k‖ ≤ 1 := by
  choose r hr using fun y : K => IsAlgClosed.exists_pow_nat_eq y hp
  refine ⟨fun k => r^[k] x, rfl, fun k => by simp only [Function.iterate_succ_apply', hr], ?_⟩
  intro k
  induction k with
  | zero => exact hx
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    have : ‖r (r^[k] x)‖ ^ p ≤ 1 := by rw [← norm_pow, hr]; exact ih
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.ne').1 this

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CompletedAlgebraicClosure
