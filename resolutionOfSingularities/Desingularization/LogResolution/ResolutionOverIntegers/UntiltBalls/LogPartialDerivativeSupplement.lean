import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallTransportProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogPartialDerivative
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Unramified.Basic
namespace Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogPartialDerivativeSupplement
section

open MvPowerSeries TrivSqZeroExt

universe u w

variable {n : ℕ} {S : Type w} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv_pow (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (l : Fin n) (x : S) (k : ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv C l (x ^ k) = k * x ^ (k - 1) * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv C l x := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv, map_pow, snd_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.dualNumberLift_fst, nsmul_eq_mul, smul_eq_mul, Nat.pred_eq_sub_one]
  ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.logCoordOrOne_mul_partialDeriv_coord_pow (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (l m : Fin n) (k : ℕ) (hk : m ∉ C.xs → k = 0) :
    C.logCoordOrOne l * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv C l (C.coord m ^ k) = (if m = l then (k : S) else 0) * C.coord m ^ k := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv_coord]
  by_cases hml : m = l
  · subst hml
    simp only [if_true, mul_one]
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne
    split_ifs with hx
    · rcases k with _ | k
      · simp
      · simp only [Nat.add_sub_cancel, pow_succ]
        ring
    · rw [hk hx]
      simp
  · simp [hml]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.logCoordOrOne_mul_partialDeriv_finset_prod_pow (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (l : Fin n) (a : Fin n → ℕ) (ha : ∀ m, m ∉ C.xs → a m = 0)
    (s : Finset (Fin n)) :
    C.logCoordOrOne l * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv C l (∏ m ∈ s, C.coord m ^ a m) =
      (if l ∈ s then (a l : S) else 0) * ∏ m ∈ s, C.coord m ^ a m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv_one]
  | insert m s hm ih =>
    have e2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.logCoordOrOne_mul_partialDeriv_coord_pow C l m (a m) (ha m)
    rw [Finset.prod_insert hm, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv_mul]
    by_cases hml : m = l
    · subst hml
      simp only [hm, if_false, zero_mul, if_true] at ih e2
      simp only [Finset.mem_insert_self, if_true]
      linear_combination (C.coord m ^ a m) * ih + (∏ x ∈ s, C.coord x ^ a x) * e2
    · simp only [hml, if_false, zero_mul] at e2
      have hl : (l ∈ insert m s) ↔ l ∈ s := by
        simp [Finset.mem_insert, Ne.symm hml]
      simp only [hl]
      linear_combination (C.coord m ^ a m) * ih + (∏ x ∈ s, C.coord x ^ a x) * e2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.logCoordOrOne_mul_partialDeriv_prod_pow (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (l : Fin n) (a : Fin n → ℕ) (ha : ∀ m, m ∉ C.xs → a m = 0) :
    C.logCoordOrOne l * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv C l (∏ m, C.coord m ^ a m) = (a l : S) * ∏ m, C.coord m ^ a m := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.logCoordOrOne_mul_partialDeriv_finset_prod_pow C l a ha]
  simp

end

end Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogPartialDerivativeSupplement
