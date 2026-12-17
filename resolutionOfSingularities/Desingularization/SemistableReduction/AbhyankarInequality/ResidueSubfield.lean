import Desingularization.SemistableReduction.AbhyankarInequality.ValueLattice
open IntermediateField
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.AbhyankarIndependenceBound

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

open Desingularization.SemistableReduction.ImmediateExtensions.ValuationSubalgebraRanks Polynomial

noncomputable instance instFieldResidueField (hw : IsTrivialOnBase k Ω w) : Field (ResidueField hw) := Ideal.Quotient.field _

noncomputable def residue (hw : IsTrivialOnBase k Ω w) (a : Ω) : ResidueField hw :=
  if h : w a ≤ 1 then Desingularization.SemistableReduction.ImmediateExtensions.ValuationSubalgebraRanks.residue hw ⟨a, h⟩ else 0

section
variable (hw : IsTrivialOnBase k Ω w)

theorem residue_of_le_one {a : Ω} (h : w a ≤ 1) : residue hw a = Desingularization.SemistableReduction.ImmediateExtensions.ValuationSubalgebraRanks.residue hw ⟨a, h⟩ := dif_pos h

include hw in
theorem valuation_algebraMap_le_one (c : k) : w (algebraMap k Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (hw c hc).le

theorem residue_add {a b : Ω} (ha : w a ≤ 1) (hb : w b ≤ 1) : residue hw (a + b) = residue hw a + residue hw b := by
  have hab : w (a + b) ≤ 1 := (w.map_add a b).trans (max_le ha hb)
  rw [residue_of_le_one hw ha, residue_of_le_one hw hb, residue_of_le_one hw hab, ← map_add]; rfl

theorem residue_mul {a b : Ω} (ha : w a ≤ 1) (hb : w b ≤ 1) : residue hw (a * b) = residue hw a * residue hw b := by
  have hab : w (a * b) ≤ 1 := by rw [map_mul]; exact mul_le_one' ha hb
  rw [residue_of_le_one hw ha, residue_of_le_one hw hb, residue_of_le_one hw hab, ← map_mul]; rfl

theorem residue_one : residue hw (1 : Ω) = 1 := by
  rw [residue_of_le_one hw (by simp), ← map_one (Desingularization.SemistableReduction.ImmediateExtensions.ValuationSubalgebraRanks.residue hw)]; rfl

theorem residue_zero : residue hw (0 : Ω) = 0 := by
  rw [residue_of_le_one hw (by simp), ← map_zero (Desingularization.SemistableReduction.ImmediateExtensions.ValuationSubalgebraRanks.residue hw)]; rfl

theorem residue_algebraMap (c : k) : residue hw (algebraMap k Ω c) = algebraMap k (ResidueField hw) c := by
  rw [residue_of_le_one hw (valuation_algebraMap_le_one hw c), ← (Desingularization.SemistableReduction.ImmediateExtensions.ValuationSubalgebraRanks.residue hw).commutes c]; rfl

theorem residue_eq_zero_iff {a : Ω} (ha : w a ≤ 1) : residue hw a = 0 ↔ w a < 1 := by
  rw [residue_of_le_one hw ha, Desingularization.SemistableReduction.ImmediateExtensions.ValuationSubalgebraRanks.residue_eq_zero_iff]

theorem residue_ne_zero {a : Ω} (ha : w a = 1) : residue hw a ≠ 0 := by
  rw [Ne, residue_eq_zero_iff hw ha.le, ha]; exact lt_irrefl _

theorem residue_eq_of_valuation_sub_lt_one {a b : Ω} (ha : w a ≤ 1) (hb : w b ≤ 1) (h : w (a - b) < 1) : residue hw a = residue hw b := by
  rw [residue_of_le_one hw ha, residue_of_le_one hw hb]; exact residue_eq_residue_of_valuation_sub_lt_one hw _ _ h

theorem valuation_sub_lt_one_of_residue_eq {a b : Ω} (ha : w a ≤ 1) (hb : w b ≤ 1) (h : residue hw a = residue hw b) :
    w (a - b) < 1 := by
  have hab : w (a - b) ≤ 1 := by
    rw [sub_eq_add_neg]; exact (w.map_add _ _).trans (max_le ha (by rw [Valuation.map_neg]; exact hb))
  have : residue hw (a - b + b) = residue hw (a - b) + residue hw b := residue_add hw hab hb
  rw [sub_add_cancel, h] at this
  have h0 : residue hw (a - b) = 0 := by
    have := congrArg (· - residue hw b) this; simpa using this.symm
  exact (residue_eq_zero_iff hw hab).1 h0

theorem residue_pow {a : Ω} (ha : w a ≤ 1) (n : ℕ) : w (a ^ n) ≤ 1 ∧ residue hw (a ^ n) = residue hw a ^ n := by
  induction n with
  | zero => simp [residue_one hw]
  | succ n ih =>
    rw [pow_succ, pow_succ, residue_mul hw ih.1 ha, ih.2]
    refine ⟨?_, rfl⟩
    rw [map_mul]; exact mul_le_one' ih.1 ha

theorem residue_sum {ι : Type*} (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, w (f i) ≤ 1) :
    w (∑ i ∈ s, f i) ≤ 1 ∧ residue hw (∑ i ∈ s, f i) = ∑ i ∈ s, residue hw (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residue_zero hw]
  | insert a s ha ih =>
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hfa := hf a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, residue_add hw hfa ih'.1, ih'.2]
    exact ⟨(w.map_add _ _).trans (max_le hfa ih'.1), rfl⟩

theorem residue_natCast (n : ℕ) : w (n : Ω) ≤ 1 ∧ residue hw (n : Ω) = n := by
  have : (n : Ω) = algebraMap k Ω n := (map_natCast _ n).symm
  rw [this, residue_algebraMap hw]
  exact ⟨valuation_algebraMap_le_one hw _, map_natCast _ n⟩

theorem residue_inv {a : Ω} (ha : w a = 1) : residue hw a⁻¹ = (residue hw a)⁻¹ := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hi : w a⁻¹ ≤ 1 := by rw [map_inv₀, ha, inv_one]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← residue_mul hw hi ha.le, inv_mul_cancel₀ ha0, residue_one hw]

theorem residue_div {a b : Ω} (ha : w a ≤ 1) (hb : w b = 1) : residue hw (a / b) = residue hw a / residue hw b := by
  have hi : w b⁻¹ ≤ 1 := by rw [map_inv₀, hb, inv_one]
  rw [div_eq_mul_inv, residue_mul hw ha hi, residue_inv hw hb, div_eq_mul_inv]

theorem residue_aeval {m : ℕ} (W : Fin m → Ω) (hW : ∀ i, w (W i) ≤ 1) (P : MvPolynomial (Fin m) k) :
    w (MvPolynomial.aeval W P) ≤ 1 ∧
      residue hw (MvPolynomial.aeval W P) = MvPolynomial.aeval (fun i => residue hw (W i)) P := by
  let W' : Fin m → valuationSubalgebra hw := fun i => ⟨W i, hW i⟩
  have h1 := coe_aeval_valuationSubalgebra hw W' P
  have h2 := Desingularization.SemistableReduction.ImmediateExtensions.ValuationSubalgebraRanks.residue_aeval hw W' P
  have hle : w (MvPolynomial.aeval W P) ≤ 1 := by
    rw [← h1]; exact (MvPolynomial.aeval W' P).2
  refine ⟨hle, ?_⟩
  rw [residue_of_le_one hw hle]
  have : (⟨MvPolynomial.aeval W P, hle⟩ : valuationSubalgebra hw) = MvPolynomial.aeval W' P := Subtype.ext h1.symm
  rw [this, h2]
  have e : (fun i => Desingularization.SemistableReduction.ImmediateExtensions.ValuationSubalgebraRanks.residue hw (W' i)) = (fun i => residue hw (W i)) :=
    funext fun i => (residue_of_le_one hw (hW i)).symm
  rw [e]

def residueSubfield (K : IntermediateField k Ω) : IntermediateField k (ResidueField hw) where
  carrier := {y | ∃ a ∈ K, w a ≤ 1 ∧ residue hw a = y}
  mul_mem' := by
    rintro _ _ ⟨a, haK, ha, rfl⟩ ⟨b, hbK, hb, rfl⟩
    exact ⟨a * b, mul_mem haK hbK, by rw [map_mul]; exact mul_le_one' ha hb, residue_mul hw ha hb⟩
  one_mem' := ⟨1, one_mem _, by simp, residue_one hw⟩
  add_mem' := by
    rintro _ _ ⟨a, haK, ha, rfl⟩ ⟨b, hbK, hb, rfl⟩
    exact ⟨a + b, add_mem haK hbK, (w.map_add a b).trans (max_le ha hb), residue_add hw ha hb⟩
  zero_mem' := ⟨0, zero_mem _, by simp, residue_zero hw⟩
  algebraMap_mem' c := ⟨algebraMap k Ω c, IntermediateField.algebraMap_mem K c, valuation_algebraMap_le_one hw c, residue_algebraMap hw c⟩
  inv_mem' := by
    rintro _ ⟨a, haK, ha, rfl⟩
    by_cases h : w a < 1
    · refine ⟨0, zero_mem _, by simp, ?_⟩
      rw [(residue_eq_zero_iff hw ha).2 h, inv_zero, residue_zero hw]
    · have ha1 : w a = 1 := le_antisymm ha (not_lt.1 h)
      exact ⟨a⁻¹, inv_mem haK, by rw [map_inv₀, ha1, inv_one], residue_inv hw ha1⟩

theorem residue_mem_residueSubfield {K : IntermediateField k Ω} {a : Ω} (haK : a ∈ K) (ha : w a ≤ 1) :
    residue hw a ∈ residueSubfield hw K := by
  show ∃ b ∈ K, w b ≤ 1 ∧ residue hw b = residue hw a
  exact ⟨a, haK, ha, rfl⟩

def LiftsResidually (K : IntermediateField k Ω) (h : Polynomial Ω) (hb : Polynomial (residueSubfield hw K)) : Prop :=
  ∀ j, w (h.coeff j) ≤ 1 ∧ residue hw (h.coeff j) = ((hb.coeff j : residueSubfield hw K) : ResidueField hw)

theorem liftsResidually_eval {K : IntermediateField k Ω} {h : Polynomial Ω} {hb : Polynomial (residueSubfield hw K)}
    (hl : LiftsResidually hw K h hb) {θ : Ω} (hθ : w θ ≤ 1) {t : residueSubfield hw K} (ht : residue hw θ = t) :
    w (h.eval θ) ≤ 1 ∧ residue hw (h.eval θ) = ((hb.eval t : residueSubfield hw K) : ResidueField hw) := by
  set n := max h.natDegree hb.natDegree + 1
  rw [eval_eq_sum_range' (n := n) (by omega), eval_eq_sum_range' (n := n) (by omega)]
  have hterm : ∀ i ∈ Finset.range n, w (h.coeff i * θ ^ i) ≤ 1 := fun i _ => by
    rw [map_mul]; exact mul_le_one' (hl i).1 (residue_pow hw hθ i).1
  obtain ⟨h1, h2⟩ := residue_sum hw _ _ hterm
  refine ⟨h1, ?_⟩
  rw [h2]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [residue_mul hw (hl i).1 (residue_pow hw hθ i).1, (residue_pow hw hθ i).2, (hl i).2, ht]

theorem liftsResidually_derivative {K : IntermediateField k Ω} {h : Polynomial Ω} {hb : Polynomial (residueSubfield hw K)}
    (hl : LiftsResidually hw K h hb) : LiftsResidually hw K (derivative h) (derivative hb) := by
  intro j
  rw [coeff_derivative, coeff_derivative]
  have hc := residue_natCast hw (j + 1)
  push_cast at hc
  refine ⟨by rw [map_mul]; exact mul_le_one' (hl (j+1)).1 hc.1, ?_⟩
  rw [residue_mul hw (hl (j+1)).1 hc.1, (hl (j+1)).2, hc.2]
  push_cast; rfl

end

end Desingularization.SemistableReduction.ImmediateExtensions.AbhyankarIndependenceBound
