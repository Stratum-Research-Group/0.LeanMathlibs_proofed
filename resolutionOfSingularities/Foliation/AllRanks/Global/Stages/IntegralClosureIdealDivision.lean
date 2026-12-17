import Mathlib
import Foliation.AllRanks.Global.Stages.FibrePrimeOverCentres

noncomputable section

namespace Foliation.AllRanks.Global.Stages.ChartLocalization

universe u

open Foliation.Statement.RationalCharts Desingularization.LogRegularModels Foliation.Compat.Torification Foliation.AllRanks.Resolution Foliation.AllRanks.Global.Stages Polynomial

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem div_pow_mem_of_mem_span_pow {O T : Subalgebra k E} (hOT : O ≤ T) {I : Set E} {d : E} (hI : ∀ y ∈ I, y / d ∈ T) :
    ∀ i : ℕ, ∀ y ∈ ((Submodule.span O I) ^ i : Submodule O E), y / d ^ i ∈ T := by
  intro i
  induction i with
  | zero =>
    intro y hy
    rw [pow_zero, Submodule.mem_one] at hy
    obtain ⟨r, rfl⟩ := hy
    rw [pow_zero, div_one]; exact hOT r.2
  | succ i ih =>
    intro y hy
    rw [pow_succ] at hy
    refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · have hb' : b / d ∈ T := by
        have hb'' : b ∈ Submodule.span O I := hb
        clear hb
        induction hb'' using Submodule.span_induction with
        | mem z hz => exact hI z hz
        | zero => rw [zero_div]; exact T.zero_mem
        | add u v _ _ hu hv => rw [add_div]; exact T.add_mem hu hv
        | smul r u _ hu =>
          show (r : E) * u / d ∈ T
          rw [mul_div_assoc]; exact T.mul_mem (hOT r.2) hu
      have e : a * b / d ^ (i + 1) = (a / d ^ i) * (b / d) := by rw [pow_succ, mul_div_mul_comm]
      rw [e]; exact T.mul_mem (ih a ha) hb'
    · rw [add_div]; exact T.add_mem ha hb

theorem isIntegral_div_of_mem_integralClosureIdeal {O T : Subalgebra k E} (hOT : O ≤ T) {I : Set E} {d x : E} (hd : d ≠ 0)
    (hI : ∀ y ∈ I, y / d ∈ T) (hx : x ∈ integralClosureIdeal O I) : IsIntegral T (x / d) := by
  classical
  obtain ⟨n, c, hn, hc, hxc⟩ := hx
  have hb : ∀ i, c i / d ^ i ∈ T := fun i => Foliation.AllRanks.Global.Stages.ChartLocalization.div_pow_mem_of_mem_span_pow hOT hI i (c i) (hc i)
  let b : ℕ → T := fun i => ⟨c (n - i) / d ^ (n - i), hb (n - i)⟩
  let p : T[X] := X ^ n + ∑ i ∈ Finset.range n, C (b i) * X ^ i
  have hdeg : (∑ i ∈ Finset.range n, C (b i) * X ^ i).degree < (n : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    exact (Finset.sup_lt_iff (α := WithBot ℕ) (WithBot.bot_lt_coe n)).mpr fun i hi =>
      lt_of_le_of_lt (degree_C_mul_X_pow_le i _) (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hi))
  refine ⟨p, monic_X_pow_add hdeg, ?_⟩
  have hdn : d ^ n ≠ 0 := pow_ne_zero _ hd
  simp only [p, eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow]
  have e : ∀ i ∈ Finset.range n, (algebraMap T E (b i)) * (x / d) ^ i = c (n - i) * x ^ i / d ^ n := by
    intro i hi
    have hi' : i ≤ n := (Finset.mem_range.1 hi).le
    show c (n - i) / d ^ (n - i) * (x / d) ^ i = _
    rw [div_pow, div_mul_div_comm, ← pow_add, Nat.sub_add_cancel hi']
  rw [Finset.sum_congr rfl e, ← Finset.sum_div, div_pow, ← add_div, hxc, zero_div]

end Foliation.AllRanks.Global.Stages.ChartLocalization
