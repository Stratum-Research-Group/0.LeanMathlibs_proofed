import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.WeightedBounds
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ChartFromBlowup
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isUnitIn_one (R : Subalgebra vk.integer K) : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by simpa using R.one_mem⟩

theorem isUnitIn_mul {R : Subalgebra vk.integer K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_inv {R : Subalgebra vk.integer K} {a : K} (ha : IsUnitIn R a) : IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem isUnitIn_pow {R : Subalgebra vk.integer K} {a : K} (ha : IsUnitIn R a) (n : ℕ) : IsUnitIn R (a ^ n) := by
  induction n with
  | zero => simpa using isUnitIn_one R
  | succ n ih => rw [pow_succ]; exact isUnitIn_mul ih ha

theorem isUnitIn_mono {R R' : Subalgebra vk.integer K} (h : R ≤ R') {a : K} (ha : IsUnitIn R a) : IsUnitIn R' a :=
  ⟨h ha.1, ha.2.1, h ha.2.2⟩

theorem toFun_zero (w : SeminormPoint vk K) : w.v 0 = 0 :=
  (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)

theorem isUnitIn_of_toFun_ne_zero {w : SeminormPoint vk K} {x : K} (hx : x ∈ w.R) (h : w.v x ≠ 0) : IsUnitIn w.R x := by
  by_contra h'
  exact h ((w.supp x hx).2 h')

theorem toFun_ne_zero_of_isUnitIn {w : SeminormPoint vk K} {x : K} (h : IsUnitIn w.R x) : w.v x ≠ 0 :=
  fun h0 => ((w.supp x h.1).1 h0) h

theorem toFun_pos_of_isUnitIn {w : SeminormPoint vk K} {x : K} (h : IsUnitIn w.R x) : 0 < w.v x :=
  lt_of_le_of_ne (w.nonneg x) (toFun_ne_zero_of_isUnitIn h).symm

theorem toFun_neg_one_le_one (w : SeminormPoint vk K) : w.v (-1) ≤ 1 := by
  have h : w.v (algebraMap k K (-1)) = 1 := by
    rcases w.triv with h | h
    · rw [h]; simp
    · exact h _ (by norm_num)
  simpa using h.le

theorem toFun_pow (w : SeminormPoint vk K) {x : K} (hx : x ∈ w.R) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, w.mul _ (w.R.pow_mem hx n) _ hx, ih, pow_succ]

theorem toFun_sum_le (w : SeminormPoint vk K) {ι : Type*} (s : Finset ι) (f : ι → K) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i ∈ s, f i ∈ w.R ∧ w.v (f i) ≤ M) : w.v (∑ i ∈ s, f i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toFun_zero, hM]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 : ∀ i ∈ s, f i ∈ w.R ∧ w.v (f i) ≤ M := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hs : ∑ i ∈ s, f i ∈ w.R := w.R.sum_mem (fun i hi => (h2 i hi).1)
    exact (w.add _ h1.1 _ hs).trans (max_le h1.2 (ih h2))

theorem toFun_ne_zero_of_support_eq_top {w : SeminormPoint vk K} (hw : w.R = ⊤) {x : K} (hx : x ≠ 0) : w.v x ≠ 0 := by
  apply toFun_ne_zero_of_isUnitIn
  rw [hw]
  exact ⟨trivial, hx, trivial⟩

theorem toFun_mul_of_support_eq_top {w : SeminormPoint vk K} (hw : w.R = ⊤) (x y : K) : w.v (x * y) = w.v x * w.v y :=
  w.mul x (by rw [hw]; trivial) y (by rw [hw]; trivial)

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ChartFromBlowup
