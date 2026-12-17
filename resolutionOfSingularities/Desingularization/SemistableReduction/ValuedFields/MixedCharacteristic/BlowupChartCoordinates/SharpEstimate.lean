import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.BlowupChartCoordinates.ChartCoordinates
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ChartRefinement.ValuationCenter
open Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ChartNormalForm
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.LocalUniformization

structure SharpEstimate (p : ℕ) {Ω Ωf : Type u} [Field Ω] [Field Ωf] (w : Valuation Ω ℝ≥0) (wf : Valuation Ωf ℝ≥0)
    (sh : Ωf →*₀ Ω) : Prop where
  isom : ∀ z, w (sh z) = wf z
  add_le : ∀ x y, wf x ≤ 1 → wf y ≤ 1 → w (sh (x + y) - (sh x + sh y)) ≤ w (p : Ω)

def groundFieldInvariant {Ω Ωf : Type u} [Field Ω] [Field Ωf] (w : Valuation Ω ℝ≥0) (wf : Valuation Ωf ℝ≥0) (sh : Ωf →*₀ Ω)
    (q : ℝ≥0) (a : Ω) (z : Ωf) : Prop := w a ≤ 1 ∧ wf z ≤ 1 ∧ w (sh z - a) ≤ q

variable {p : ℕ} {Ω Ωf : Type u} [Field Ω] [Field Ωf] {w : Valuation Ω ℝ≥0} {wf : Valuation Ωf ℝ≥0}
  {sh : Ωf →*₀ Ω} {q : ℝ≥0}

namespace groundFieldInvariant

theorem mono {q' : ℝ≥0} (h : q ≤ q') {a : Ω} {z : Ωf} (H : groundFieldInvariant w wf sh q a z) : groundFieldInvariant w wf sh q' a z :=
  ⟨H.1, H.2.1, H.2.2.trans h⟩

theorem zero : groundFieldInvariant w wf sh q 0 0 := ⟨by simp, by simp, by simp⟩
theorem one : groundFieldInvariant w wf sh q 1 1 := ⟨by simp, by simp, by simp⟩

theorem add (T : SharpEstimate p w wf sh) (hq : w (p : Ω) ≤ q) {a b : Ω} {z y : Ωf} (h1 : groundFieldInvariant w wf sh q a z)
    (h2 : groundFieldInvariant w wf sh q b y) : groundFieldInvariant w wf sh q (a + b) (z + y) := by
  refine ⟨(w.map_add _ _).trans (max_le h1.1 h2.1), (wf.map_add _ _).trans (max_le h1.2.1 h2.2.1), ?_⟩
  rw [show sh (z + y) - (a + b) = (sh (z + y) - (sh z + sh y)) + ((sh z - a) + (sh y - b)) by ring]
  exact (w.map_add _ _).trans (max_le ((T.add_le z y h1.2.1 h2.2.1).trans hq)
    ((w.map_add _ _).trans (max_le h1.2.2 h2.2.2)))

theorem mul (T : SharpEstimate p w wf sh) {a b : Ω} {z y : Ωf} (h1 : groundFieldInvariant w wf sh q a z)
    (h2 : groundFieldInvariant w wf sh q b y) : groundFieldInvariant w wf sh q (a * b) (z * y) := by
  refine ⟨by rw [map_mul]; exact mul_le_one' h1.1 h2.1, by rw [map_mul]; exact mul_le_one' h1.2.1 h2.2.1, ?_⟩
  rw [map_mul, show sh z * sh y - a * b = (sh z - a) * sh y + a * (sh y - b) by ring]
  refine (w.map_add _ _).trans (max_le ?_ ?_)
  · rw [map_mul, T.isom]; exact (mul_le_of_le_one_right zero_le h2.2.1).trans h1.2.2
  · rw [map_mul]; exact (mul_le_of_le_one_left zero_le h1.1).trans h2.2.2

theorem neg_one (T : SharpEstimate p w wf sh) (hq : w (p : Ω) ≤ q) : groundFieldInvariant w wf sh q (-1) (-1) := by
  refine ⟨by simp, by simp, ?_⟩
  have h := T.add_le (-1) 1 (by simp) (by simp)
  rw [neg_add_cancel, map_zero, map_one, zero_sub, Valuation.map_neg] at h
  rw [sub_neg_eq_add]
  exact h.trans hq

theorem neg (T : SharpEstimate p w wf sh) (hq : w (p : Ω) ≤ q) {a : Ω} {z : Ωf} (h : groundFieldInvariant w wf sh q a z) :
    groundFieldInvariant w wf sh q (-a) (-z) := by
  have := (neg_one T hq).mul T h
  simpa using this

theorem sub (T : SharpEstimate p w wf sh) (hq : w (p : Ω) ≤ q) {a b : Ω} {z y : Ωf} (h1 : groundFieldInvariant w wf sh q a z)
    (h2 : groundFieldInvariant w wf sh q b y) : groundFieldInvariant w wf sh q (a - b) (z - y) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h1.add T hq (h2.neg T hq)

theorem pow (T : SharpEstimate p w wf sh) {a : Ω} {z : Ωf} (h : groundFieldInvariant w wf sh q a z) (n : ℕ) :
    groundFieldInvariant w wf sh q (a ^ n) (z ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul T h

theorem natCast (T : SharpEstimate p w wf sh) (hq : w (p : Ω) ≤ q) (n : ℕ) : groundFieldInvariant w wf sh q (n : Ω) (n : Ωf) := by
  induction n with
  | zero => simpa using zero
  | succ n ih => push_cast; exact ih.add T hq one

theorem sum (T : SharpEstimate p w wf sh) (hq : w (p : Ω) ≤ q) {ι : Type*} (s : Finset ι) {a : ι → Ω} {z : ι → Ωf}
    (h : ∀ i ∈ s, groundFieldInvariant w wf sh q (a i) (z i)) : groundFieldInvariant w wf sh q (∑ i ∈ s, a i) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add T hq (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod (T : SharpEstimate p w wf sh) {ι : Type*} (s : Finset ι) {a : ι → Ω} {z : ι → Ωf}
    (h : ∀ i ∈ s, groundFieldInvariant w wf sh q (a i) (z i)) : groundFieldInvariant w wf sh q (∏ i ∈ s, a i) (∏ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul T (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem norm_eq (T : SharpEstimate p w wf sh) {a : Ω} {z : Ωf} (h : groundFieldInvariant w wf sh q a z) (hz : q < wf z) : w a = wf z := by
  rw [← T.isom]
  refine Valuation.map_eq_of_sub_lt w ?_
  rw [Valuation.map_sub_swap, T.isom]
  exact h.2.2.trans_lt hz

theorem lt_one_iff (T : SharpEstimate p w wf sh) (hq1 : q < 1) {a : Ω} {z : Ωf} (h : groundFieldInvariant w wf sh q a z) :
    w a < 1 ↔ wf z < 1 := by
  constructor
  · intro ha
    rw [← T.isom, show sh z = (sh z - a) + a by ring]
    exact w.map_add_lt (h.2.2.trans_lt hq1) ha
  · intro hz
    rw [show a = sh z - (sh z - a) by ring]
    exact w.map_sub_lt (by rw [T.isom]; exact hz) (h.2.2.trans_lt hq1)

theorem eq_one_iff (T : SharpEstimate p w wf sh) (hq1 : q < 1) {a : Ω} {z : Ωf} (h : groundFieldInvariant w wf sh q a z) :
    w a = 1 ↔ wf z = 1 := by
  have := h.lt_one_iff T hq1
  constructor
  · intro ha; exact le_antisymm h.2.1 (not_lt.1 fun hz => absurd (this.2 hz) (by rw [ha]; exact lt_irrefl _))
  · intro hz; exact le_antisymm h.1 (not_lt.1 fun ha => absurd (this.1 ha) (by rw [hz]; exact lt_irrefl _))

theorem eval (T : SharpEstimate p w wf sh) (hq : w (p : Ω) ≤ q) {P : Polynomial Ω} {Pf : Polynomial Ωf}
    (hP : ∀ i, groundFieldInvariant w wf sh q (P.coeff i) (Pf.coeff i)) {a : Ω} {z : Ωf} (h : groundFieldInvariant w wf sh q a z) :
    groundFieldInvariant w wf sh q (P.eval a) (Pf.eval z) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (le_max_left P.natDegree Pf.natDegree)),
    eval_eq_sum_range' (Nat.lt_succ_of_le (le_max_right P.natDegree Pf.natDegree))]
  exact sum T hq _ fun i _ => (hP i).mul T (h.pow T i)

theorem deriv (T : SharpEstimate p w wf sh) (hq : w (p : Ω) ≤ q) {P : Polynomial Ω} {Pf : Polynomial Ωf}
    (hP : ∀ i, groundFieldInvariant w wf sh q (P.coeff i) (Pf.coeff i)) (i : ℕ) :
    groundFieldInvariant w wf sh q ((derivative P).coeff i) ((derivative Pf).coeff i) := by
  rw [coeff_derivative, coeff_derivative]
  have := natCast (w := w) (wf := wf) (sh := sh) T hq (i + 1)
  push_cast at this
  exact (hP (i + 1)).mul T this

end groundFieldInvariant

section
variable {k : Type u} [Field k] [Algebra k Ω] {kf : Type u} [Field kf] [Algebra kf Ωf]

theorem mem_adjoin_of_map (T : SharpEstimate p w wf sh) (hq : w (p : Ω) ≤ q) {S : Set Ω} {Sf : Set Ωf}
    (hS : ∀ z ∈ Sf, ∃ a ∈ S, groundFieldInvariant w wf sh q a z)
    (hc : ∀ c : valuationRing kf wf, ∃ c' : valuationRing k w, groundFieldInvariant w wf sh q (algebraMap (valuationRing k w) Ω c') (algebraMap (valuationRing kf wf) Ωf c)) :
    ∀ z ∈ Algebra.adjoin (valuationRing kf wf) Sf, ∃ a ∈ Algebra.adjoin (valuationRing k w) S, groundFieldInvariant w wf sh q a z := by
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem z hz => obtain ⟨a, ha, h⟩ := hS z hz; exact ⟨a, Algebra.subset_adjoin ha, h⟩
  | algebraMap c => obtain ⟨c', h⟩ := hc c; exact ⟨_, Subalgebra.algebraMap_mem _ c', h⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨a, ha, h1⟩ := ihx
    obtain ⟨b, hb, h2⟩ := ihy
    exact ⟨a + b, add_mem ha hb, h1.add T hq h2⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨a, ha, h1⟩ := ihx
    obtain ⟨b, hb, h2⟩ := ihy
    exact ⟨a * b, mul_mem ha hb, h1.mul T h2⟩

end

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ChartNormalForm
