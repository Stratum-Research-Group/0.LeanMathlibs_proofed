import Desingularization.LogResolution.UniformizationStates.IntegralCoordinateDegreeBound
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ClosureOfAdjoinRange

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem norm_add_le_max (x y : Ω) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := IsUltrametricDist.norm_add_le_max x y

theorem norm_sub_le_max (x y : Ω) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using norm_add_le_max x (-y)

variable (Ω) in
def unitBall : Subring Ω where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem mem_unitBall {x : Ω} : x ∈ unitBall Ω ↔ ‖x‖ ≤ 1 := Iff.rfl

variable (Ω) in
def maximalIdeal : Ideal (unitBall Ω) where
  carrier := {x | ‖(x : Ω)‖ < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Subring.coe_add] at *
    exact lt_of_le_of_lt (norm_add_le_max _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, norm_mul] at *
    calc ‖(c : Ω)‖ * ‖(x : Ω)‖ ≤ 1 * ‖(x : Ω)‖ :=
          mul_le_mul_of_nonneg_right c.2 (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hx

theorem mem_maximalIdeal {x : unitBall Ω} : x ∈ maximalIdeal Ω ↔ ‖(x : Ω)‖ < 1 := Iff.rfl

instance instIsMaximalMaximalIdeal : (maximalIdeal Ω).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨by simp [mem_maximalIdeal], fun J x _ hx hxJ => ?_⟩
  have h1 : ‖(x : Ω)‖ = 1 := le_antisymm x.2 (not_lt.1 hx)
  have hx0 : (x : Ω) ≠ 0 := by intro h; rw [h, norm_zero] at h1; exact zero_ne_one h1
  have hi : (x : Ω)⁻¹ ∈ unitBall Ω := by rw [mem_unitBall, norm_inv, h1, inv_one]
  have : (1 : unitBall Ω) = ⟨_, hi⟩ * x := by ext; simp [hx0]
  rw [this]; exact J.mul_mem_left _ hxJ

variable (Ω) in
abbrev residueField : Type u := unitBall Ω ⧸ maximalIdeal Ω

noncomputable instance instFieldResidueField : Field (residueField Ω) := Ideal.Quotient.field _

noncomputable def residue (x : Ω) : residueField Ω :=
  if h : ‖x‖ ≤ 1 then Ideal.Quotient.mk _ ⟨x, h⟩ else 0

theorem residue_eq_quotientMk {x : Ω} (h : ‖x‖ ≤ 1) : residue x = Ideal.Quotient.mk (maximalIdeal Ω) ⟨x, h⟩ := by
  simp [residue, h]

theorem quotientMk_eq_residue (x : unitBall Ω) : Ideal.Quotient.mk (maximalIdeal Ω) x = residue (x : Ω) := by
  rw [residue_eq_quotientMk x.2]

theorem residue_eq_zero_iff {x : Ω} (h : ‖x‖ ≤ 1) : residue x = 0 ↔ ‖x‖ < 1 := by
  rw [residue_eq_quotientMk h, Ideal.Quotient.eq_zero_iff_mem, mem_maximalIdeal]

theorem residue_zero : residue (0 : Ω) = 0 := (residue_eq_zero_iff (by simp)).2 (by simp)

theorem residue_one : residue (1 : Ω) = 1 := by
  rw [residue_eq_quotientMk (by simp)]; exact map_one _

theorem residue_add {x y : Ω} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue (x + y) = residue x + residue y := by
  have h := map_add (Ideal.Quotient.mk (maximalIdeal Ω)) (⟨x, hx⟩ : unitBall Ω) ⟨y, hy⟩
  rw [quotientMk_eq_residue, quotientMk_eq_residue, quotientMk_eq_residue] at h; exact h

theorem residue_mul {x y : Ω} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue (x * y) = residue x * residue y := by
  have h := map_mul (Ideal.Quotient.mk (maximalIdeal Ω)) (⟨x, hx⟩ : unitBall Ω) ⟨y, hy⟩
  rw [quotientMk_eq_residue, quotientMk_eq_residue, quotientMk_eq_residue] at h; exact h

theorem residue_neg {x : Ω} (hx : ‖x‖ ≤ 1) : residue (-x) = - residue x := by
  have h := map_neg (Ideal.Quotient.mk (maximalIdeal Ω)) (⟨x, hx⟩ : unitBall Ω)
  rw [quotientMk_eq_residue, quotientMk_eq_residue] at h; exact h

theorem residue_sub {x y : Ω} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue (x - y) = residue x - residue y := by
  rw [sub_eq_add_neg, residue_add hx (by rwa [norm_neg]), residue_neg hy, sub_eq_add_neg]

theorem residue_eq_residue_iff {x y : Ω} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue x = residue y ↔ ‖x - y‖ < 1 := by
  rw [← sub_eq_zero, ← residue_sub hx hy, residue_eq_zero_iff ((norm_sub_le_max x y).trans (max_le hx hy))]

theorem norm_eq_one_of_residue_ne_zero {x : Ω} (hx : ‖x‖ ≤ 1) (h : residue x ≠ 0) : ‖x‖ = 1 :=
  le_antisymm hx (not_lt.1 fun h' => h ((residue_eq_zero_iff hx).2 h'))

theorem residue_ne_zero {x : Ω} (h : ‖x‖ = 1) : residue x ≠ 0 := by
  rw [Ne, residue_eq_zero_iff h.le, h]; exact lt_irrefl 1

theorem residue_inv {x : Ω} (h : ‖x‖ = 1) : residue x⁻¹ = (residue x)⁻¹ := by
  have hx0 : x ≠ 0 := by intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
  have hi : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv, h, inv_one]
  exact eq_inv_of_mul_eq_one_left (by rw [← residue_mul hi h.le, inv_mul_cancel₀ hx0, residue_one])

theorem residue_pow {x : Ω} (hx : ‖x‖ ≤ 1) (n : ℕ) : residue (x ^ n) = residue x ^ n := by
  induction n with
  | zero => simp [residue_one]
  | succ n ih =>
    rw [pow_succ, residue_mul (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx) hx, ih, pow_succ]

theorem norm_sum_le_one {ι : Type*} (t : Finset ι) (f : ι → Ω) (h : ∀ i ∈ t, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ t, f i‖ ≤ 1 :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one h

theorem norm_prod_le_one {ι : Type*} (t : Finset ι) (f : ι → Ω) (h : ∀ i ∈ t, ‖f i‖ ≤ 1) :
    ‖∏ i ∈ t, f i‖ ≤ 1 := by
  rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) h

theorem residue_sum {ι : Type*} (t : Finset ι) (f : ι → Ω) (h : ∀ i ∈ t, ‖f i‖ ≤ 1) :
    residue (∑ i ∈ t, f i) = ∑ i ∈ t, residue (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [residue_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      residue_add (h a (Finset.mem_insert_self _ _))
        (norm_sum_le_one _ _ fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem residue_prod {ι : Type*} (t : Finset ι) (f : ι → Ω) (h : ∀ i ∈ t, ‖f i‖ ≤ 1) :
    residue (∏ i ∈ t, f i) = ∏ i ∈ t, residue (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [residue_one]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      residue_mul (h a (Finset.mem_insert_self _ _))
        (norm_prod_le_one _ _ fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

end ClosureOfAdjoinRange
end Desingularization.LogResolution.AlgClosedValuedFields
