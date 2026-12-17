import Mathlib
import Foliation.AllRanks.Local.GoodLocus.PowerSeriesArcCoordinateChange

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open MvPowerSeries Statement.RationalCharts CodimOne.PowerSeries CodimOne.ClosedForms TerminalCase

variable {K : Type u} [Field K] {n : ℕ}

def arcWeights (n L : ℕ) : Option (Fin n) → ℕ := fun v => v.elim 1 (fun i => n * L + (i.val + 1) * L)

theorem weightedOrder_arcWeights_add_le_derivation (Z : Derivation K (MvPowerSeries (Option (Fin n)) K) (MvPowerSeries (Option (Fin n)) K))
    (hZt : Z (X none) = 0) (Lm : Matrix (Fin n) (Fin n) (MvPowerSeries (Option (Fin n)) K))
    (hY : ∀ i, Z (X (some i)) - ∑ l, Lm i l * X (some l) ∈ curveIdeal K n ^ 2)
    (hLm : ∀ i l, l ≤ i → Lm i l ∈ curveIdeal K n) (L : ℕ) (f : MvPowerSeries (Option (Fin n)) K) :
    f.weightedOrder (arcWeights n L) + L ≤ (Z f).weightedOrder (arcWeights n L) := by
  classical
  set w := arcWeights n L with hw
  set N := n * L with hN
  have hws : ∀ i : Fin n, w (some i) = N + (i.val + 1) * L := fun _ => rfl
  have hI1 : ∀ f ∈ curveIdeal K n, ((N + L : ℕ) : ℕ∞) ≤ f.weightedOrder w := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [weightedOrder_X_eq, hws]; exact_mod_cast (by nlinarith : N + L ≤ N + (i.val + 1) * L)
    | zero => simp [weightedOrder_zero]
    | add x y _ _ hx hy => exact le_trans (le_min hx hy) (min_weightedOrder_le_add w)
    | smul r x _ hx => exact le_trans hx (le_trans le_add_self (le_weightedOrder_mul w))
  have hI2 : ∀ f ∈ curveIdeal K n ^ 2, ((2 * (N + L) : ℕ) : ℕ∞) ≤ f.weightedOrder w := by
    intro f hf
    rw [pow_two] at hf
    refine Submodule.mul_induction_on hf (fun x hx y hy => ?_) fun x y hx hy => le_trans (le_min hx hy) (min_weightedOrder_le_add w)
    refine le_trans ?_ (le_weightedOrder_mul w)
    refine le_trans (le_of_eq ?_) (add_le_add (hI1 x hx) (hI1 y hy))
    push_cast; ring
  have hYx : ∀ i : Fin n, ((w (some i) + L : ℕ) : ℕ∞) ≤ (Z (X (some i))).weightedOrder w := by
    intro i
    have e : Z (X (some i)) = ∑ l, Lm i l * X (some l) + (Z (X (some i)) - ∑ l, Lm i l * X (some l)) := by ring
    rw [e]
    refine le_trans (le_min (le_weightedOrder_sum w _ _ _ fun l _ => ?_) ?_) (min_weightedOrder_le_add w)
    · refine le_trans ?_ (le_weightedOrder_mul w)
      rw [weightedOrder_X_eq, hws]
      by_cases hli : l ≤ i
      · have h1 := hI1 _ (hLm i l hli)
        refine le_trans ?_ (add_le_add h1 le_rfl)
        rw [hws]; push_cast
        have : (i.val : ℕ) ≤ n := i.isLt.le
        exact_mod_cast (by nlinarith : N + (i.val + 1) * L + L ≤ N + L + (N + (l.val + 1) * L))
      · push Not at hli
        refine le_trans ?_ le_add_self
        rw [hws]
        have : i.val + 1 ≤ l.val := hli
        exact_mod_cast (by nlinarith : N + (i.val + 1) * L + L ≤ N + (l.val + 1) * L)
    · refine le_trans ?_ (hI2 _ (hY i))
      rw [hws]
      have : (i.val : ℕ) < n := i.isLt
      exact_mod_cast (by nlinarith : N + (i.val + 1) * L + L ≤ 2 * (N + L))
  have hterm : ∀ (g h : MvPowerSeries (Option (Fin n)) K) (v : Option (Fin n)),
      ((w v + L : ℕ) : ℕ∞) ≤ g.weightedOrder w → h.weightedOrder w + L ≤ (g * MvPowerSeries.pderiv (R := K) v h).weightedOrder w := by
    intro g h v hg
    refine le_trans ?_ (le_weightedOrder_mul w)
    induction hh : h.weightedOrder w using ENat.recTopCoe with
    | top =>
      rw [weightedOrder_eq_top_iff] at hh
      rw [hh, map_zero, weightedOrder_zero]; simp
    | coe m =>
      by_cases hm : w v ≤ m
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
        have := le_weightedOrder_pderiv w v h r (by rw [hh]; push_cast; rw [add_comm])
        refine le_trans (le_of_eq ?_) (add_le_add hg this)
        push_cast; ring
      · push Not at hm
        exact le_trans (by exact_mod_cast (by omega : m + L ≤ w v + L)) (le_trans hg le_self_add)
  rw [derivation_eq_sum_pderiv]
  refine le_weightedOrder_sum w _ _ _ fun v _ => ?_
  cases v with
  | none => rw [hZt, MulZeroClass.zero_mul, weightedOrder_zero]; exact le_top
  | some i => exact hterm _ _ _ (hYx i)

theorem derivation_includeTVariable_eq_zero (Y : Derivation K (MvPowerSeries (Option (Fin n)) K) (MvPowerSeries (Option (Fin n)) K))
    (hYt : Y (X none) = 0) (f : PowerSeries K) : Y (includeTVariable K n f) = 0 := by
  classical
  rw [derivation_eq_sum_pderiv]
  refine Finset.sum_eq_zero fun v _ => ?_
  cases v with
  | none => rw [hYt, MulZeroClass.zero_mul]
  | some i => rw [pderiv_some_includeTVariable, MulZeroClass.mul_zero]

end Foliation.AllRanks.Local.GoodLocus
