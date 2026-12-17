import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.LimitFields.RationalRankValueGroup
open IntermediateField
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit

section
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {m : ℕ}

theorem aeval_mk (s : Finset (Fin m →₀ ℕ)) (f : (Fin m →₀ ℕ) → R) (x : Fin m → A) :
    MvPolynomial.aeval x (∑ d ∈ s, MvPolynomial.monomial d (f d)) = ∑ d ∈ s, algebraMap R A (f d) * ∏ i, x i ^ d i := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]

theorem coeff_mk (s : Finset (Fin m →₀ ℕ)) (f : (Fin m →₀ ℕ) → R) (e : Fin m →₀ ℕ) :
    (∑ d ∈ s, MvPolynomial.monomial d (f d)).coeff e = if e ∈ s then f e else 0 := by
  classical
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']

theorem aeval_eq_sum_support (P : MvPolynomial (Fin m) R) (x : Fin m → A) :
    MvPolynomial.aeval x P = ∑ d ∈ P.support, algebraMap R A (P.coeff d) * ∏ i, x i ^ d i := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']

end

theorem isResidueAlgIndependent_of_isUnit {C K : Type u} [Field C] [Field K] [Algebra C K] {vC : Valuation C ℝ≥0} {v : Valuation K ℝ≥0} {m : ℕ}
    {W : Fin m → K} (h : Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent vC v W) (i : Fin m) : v (W i) = 1 := by
  classical
  have := h (MvPolynomial.X i) (fun d => by
    rw [MvPolynomial.coeff_X']; split_ifs <;> simp) ⟨Finsupp.single i 1, by simp⟩
  simpa using this

variable {p : ℕ} [Fact p.Prime] {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} [MixedCharValuedField p w]

def relation (z : tiltIntegers p w) (a : Ω) : Prop := w (untilt p w z - a) < 1

theorem relation.le_one {z : tiltIntegers p w} {a : Ω} (h : relation z a) : w a ≤ 1 := by
  have : a = untilt p w z - (untilt p w z - a) := by ring
  rw [this]
  exact (w.map_sub _ _).trans (max_le (valuation_untilt_le_one p w z) h.le)

theorem relation.add {x y : tiltIntegers p w} {a b : Ω} (h1 : relation x a) (h2 : relation y b) : relation (x + y) (a + b) := by
  have : untilt p w (x + y) - (a + b) = (untilt p w (x + y) - (untilt p w x + untilt p w y)) +
      ((untilt p w x - a) + (untilt p w y - b)) := by ring
  unfold relation
  rw [this]
  exact lt_of_le_of_lt (w.map_add _ _) (max_lt (lt_of_le_of_lt (valuation_untilt_add_sub_le x y) MixedCharValuedField.wp_lt)
    (lt_of_le_of_lt (w.map_add _ _) (max_lt h1 h2)))

theorem relation.mul {x y : tiltIntegers p w} {a b : Ω} (h1 : relation x a) (h2 : relation y b) : relation (x * y) (a * b) := by
  have : untilt p w (x * y) - a * b = (untilt p w x - a) * untilt p w y + a * (untilt p w y - b) := by
    rw [map_mul]; ring
  unfold relation
  rw [this]
  refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (valuation_untilt_le_one p w y)) h1
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le h1.le_one) h2

theorem relation.one : relation (1 : tiltIntegers p w) (1 : Ω) := by unfold relation; simp

theorem relation.zero : relation (0 : tiltIntegers p w) (0 : Ω) := by
  unfold relation
  rw [sub_zero, valuation_untilt, map_zero]; exact one_pos

theorem relation.pow {x : tiltIntegers p w} {a : Ω} (h : relation x a) (j : ℕ) : relation (x ^ j) (a ^ j) := by
  induction j with
  | zero => simpa using relation.one
  | succ j ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem relation.prod {ι : Type*} (s : Finset ι) {x : ι → tiltIntegers p w} {a : ι → Ω} (h : ∀ i ∈ s, relation (x i) (a i)) :
    relation (∏ i ∈ s, x i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using relation.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem relation.sum {ι : Type*} (s : Finset ι) {x : ι → tiltIntegers p w} {a : ι → Ω} (h : ∀ i ∈ s, relation (x i) (a i)) :
    relation (∑ i ∈ s, x i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using relation.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem relation.isUnit_iff {z : tiltIntegers p w} {a : Ω} (h : relation z a) : tiltValuation p w z = 1 ↔ w a = 1 := by
  rw [← valuation_untilt]
  constructor
  · intro h1
    rw [← h1]
    exact Valuation.map_eq_of_sub_lt w (by rw [Valuation.map_sub_swap, h1]; exact h)
  · intro h1
    rw [← h1]
    exact Valuation.map_eq_of_sub_lt w (by rw [h1]; exact h)

theorem relation.aeval {m : ℕ} (s : Finset (Fin m →₀ ℕ)) {c₀ : (Fin m →₀ ℕ) → tiltIntegers p w} {c' : (Fin m →₀ ℕ) → Ω}
    {W₀ : Fin m → tiltIntegers p w} {a : Fin m → Ω} (hc : ∀ d ∈ s, relation (c₀ d) (c' d)) (hW : ∀ i, relation (W₀ i) (a i)) :
    relation (∑ d ∈ s, c₀ d * ∏ i, W₀ i ^ d i) (∑ d ∈ s, c' d * ∏ i, a i ^ d i) :=
  relation.sum s fun d hd => (hc d hd).mul (relation.prod _ fun i _ => (hW i).pow _)

theorem relation.of_dist_lt {x y : tiltIntegers p w} {a : Ω} (h : relation x a) (hxy : tiltValuation p w (y - x) < 1) : relation y a := by
  have h1 := valuation_untilt_add_sub_le (y - x) x
  rw [sub_add_cancel] at h1
  have : untilt p w y - a = (untilt p w y - (untilt p w (y - x) + untilt p w x)) + untilt p w (y - x) +
      (untilt p w x - a) := by ring
  unfold relation
  rw [this]
  refine lt_of_le_of_lt (w.map_add _ _) (max_lt (lt_of_le_of_lt (w.map_add _ _) (max_lt
    (lt_of_le_of_lt h1 MixedCharValuedField.wp_lt) ?_)) h)
  rw [valuation_untilt]; exact hxy

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit
