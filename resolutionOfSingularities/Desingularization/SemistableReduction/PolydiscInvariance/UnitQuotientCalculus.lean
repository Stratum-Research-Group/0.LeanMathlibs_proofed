import Desingularization.SemistableReduction.PolydiscInvariance.WeightedBounds
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ChartComesFromInvariantBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_one (R : Subalgebra k K) : Desingularization.LogRegularModels.IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by simpa using R.one_mem⟩

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (hb : Desingularization.LogRegularModels.IsUnitIn R b) : Desingularization.LogRegularModels.IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_inv {R : Subalgebra k K} {a : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) : Desingularization.LogRegularModels.IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem isUnitIn_pow {R : Subalgebra k K} {a : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (n : ℕ) : Desingularization.LogRegularModels.IsUnitIn R (a ^ n) := by
  induction n with
  | zero => simpa using isUnitIn_one R
  | succ n ih => rw [pow_succ]; exact isUnitIn_mul ih ha

theorem isUnitIn_of_mul_left {R : Subalgebra k K} {a b : K} (ha : a ∈ R) (hb : b ∈ R) (h : Desingularization.LogRegularModels.IsUnitIn R (a * b)) :
    Desingularization.LogRegularModels.IsUnitIn R a := by
  have hb0 : b ≠ 0 := right_ne_zero_of_mul h.2.1
  have ha0 : a ≠ 0 := left_ne_zero_of_mul h.2.1
  refine ⟨ha, ha0, ?_⟩
  have : a⁻¹ = b * (a * b)⁻¹ := by field_simp
  rw [this]; exact R.mul_mem hb h.2.2

theorem isUnitIn_mono {R R' : Subalgebra k K} (h : R ≤ R') {a : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) : Desingularization.LogRegularModels.IsUnitIn R' a :=
  ⟨h ha.1, ha.2.1, h ha.2.2⟩

theorem div_mul_div_cancel_of_ne_zero {a b c : K} (hb : b ≠ 0) : a / b * (b / c) = a / c := by
  rw [div_mul_div_comm, mul_comm a b, mul_div_mul_left _ _ hb]

theorem isUnitIn_div_trans {R : Subalgebra k K} {a b c : K} (h1 : Desingularization.LogRegularModels.IsUnitIn R (a / b)) (h2 : Desingularization.LogRegularModels.IsUnitIn R (b / c)) (hb : b ≠ 0) :
    Desingularization.LogRegularModels.IsUnitIn R (a / c) := by
  rw [← div_mul_div_cancel_of_ne_zero hb]; exact isUnitIn_mul h1 h2

theorem apply_zero (w : Desingularization.LogRegularModels.SeminormPoint k K) : w.v 0 = 0 :=
  (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)

theorem isUnitIn_of_apply_ne_zero {w : Desingularization.LogRegularModels.SeminormPoint k K} {x : K} (hx : x ∈ w.R) (h : w.v x ≠ 0) : Desingularization.LogRegularModels.IsUnitIn w.R x := by
  by_contra h'; exact h ((w.supp x hx).2 h')

theorem apply_ne_zero_of_isUnitIn {w : Desingularization.LogRegularModels.SeminormPoint k K} {x : K} (h : Desingularization.LogRegularModels.IsUnitIn w.R x) : w.v x ≠ 0 := fun h0 => ((w.supp x h.1).1 h0) h

theorem apply_pos_of_isUnitIn {w : Desingularization.LogRegularModels.SeminormPoint k K} {x : K} (h : Desingularization.LogRegularModels.IsUnitIn w.R x) : 0 < w.v x :=
  lt_of_le_of_ne (w.nonneg x) (apply_ne_zero_of_isUnitIn h).symm

theorem apply_neg_one_le_one (w : Desingularization.LogRegularModels.SeminormPoint k K) : w.v (-1) ≤ 1 := by
  have := w.triv (-1); simpa using this

theorem apply_pow (w : Desingularization.LogRegularModels.SeminormPoint k K) {x : K} (hx : x ∈ w.R) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, w.mul _ (w.R.pow_mem hx n) _ hx, ih, pow_succ]

theorem apply_sum_le (w : Desingularization.LogRegularModels.SeminormPoint k K) {ι : Type*} (s : Finset ι) (f : ι → K) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i ∈ s, f i ∈ w.R ∧ w.v (f i) ≤ M) : w.v (∑ i ∈ s, f i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [apply_zero, hM]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 : ∀ i ∈ s, f i ∈ w.R ∧ w.v (f i) ≤ M := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hs : ∑ i ∈ s, f i ∈ w.R := w.R.sum_mem (fun i hi => (h2 i hi).1)
    exact (w.add _ h1.1 _ hs).trans (max_le h1.2 (ih h2))

theorem apply_ne_zero_of_ring_eq_top {w : Desingularization.LogRegularModels.SeminormPoint k K} (hw : w.R = ⊤) {x : K} (hx : x ≠ 0) : w.v x ≠ 0 := by
  apply apply_ne_zero_of_isUnitIn
  rw [hw]; exact ⟨trivial, hx, trivial⟩

theorem apply_mul_of_ring_eq_top {w : Desingularization.LogRegularModels.SeminormPoint k K} (hw : w.R = ⊤) (x y : K) : w.v (x * y) = w.v x * w.v y :=
  w.mul x (by rw [hw]; trivial) y (by rw [hw]; trivial)

end
end Desingularization.SemistableReduction.CubeTranslations.ChartComesFromInvariantBlowup
