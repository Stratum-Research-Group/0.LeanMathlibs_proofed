import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TensorSpectrum

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {R : Type u} [CommRing R]

structure IsMultiplicativeSeminorm (x : R → ℝ) : Prop where
  mul : ∀ a b, x (a * b) = x a * x b
  add : ∀ a b, x (a + b) ≤ max (x a) (x b)
  one : x 1 = 1
  zero : x 0 = 0
  nonneg : ∀ a, 0 ≤ x a
  neg : ∀ a, x (-a) = x a

theorem IsMultiplicativeSeminorm.le_max_sub {x : R → ℝ} (hx : IsMultiplicativeSeminorm x) (a b : R) : x a ≤ max (x b) (x (a - b)) := by
  have h := hx.add b (a - b)
  rwa [add_sub_cancel] at h

theorem IsMultiplicativeSeminorm.eq_of_sub_eq_zero {x : R → ℝ} (hx : IsMultiplicativeSeminorm x) {a b : R} (h : x (a - b) = 0) : x a = x b := by
  have h1 := hx.le_max_sub a b
  have h2 := hx.le_max_sub b a
  rw [← neg_sub, hx.neg, h] at h2
  rw [h] at h1
  exact le_antisymm (h1.trans (max_le le_rfl (hx.nonneg b)))
    (h2.trans (max_le le_rfl (hx.nonneg a)))

def kerIdeal (x : R → ℝ) (hx : IsMultiplicativeSeminorm x) : Ideal R where
  carrier := {r | x r = 0}
  add_mem' := by
    intro a b ha hb
    exact le_antisymm ((hx.add a b).trans (by simp only [Set.mem_setOf_eq] at ha hb; simp [ha, hb]))
      (hx.nonneg _)
  zero_mem' := hx.zero
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_setOf_eq] at ha ⊢
    rw [smul_eq_mul, hx.mul, ha, mul_zero]

theorem mem_kerIdeal {x : R → ℝ} {hx : IsMultiplicativeSeminorm x} {r : R} : r ∈ kerIdeal x hx ↔ x r = 0 := Iff.rfl

instance instIsPrimeKerIdeal (x : R → ℝ) (hx : IsMultiplicativeSeminorm x) : (kerIdeal x hx).IsPrime where
  ne_top' := by
    intro h
    have : (1 : R) ∈ kerIdeal x hx := h ▸ Submodule.mem_top
    rw [mem_kerIdeal, hx.one] at this
    exact one_ne_zero this
  mem_or_mem' := by
    intro a b h
    rw [mem_kerIdeal, hx.mul] at h
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl h
    · exact Or.inr h

variable (x : R → ℝ) (hx : IsMultiplicativeSeminorm x)

noncomputable def quotientFun : R ⧸ kerIdeal x hx → ℝ := fun d => x (Function.surjInv Ideal.Quotient.mk_surjective d)

variable {x}

theorem quotientFun_mk (r : R) : quotientFun x hx (Ideal.Quotient.mk _ r) = x r := by
  unfold quotientFun
  apply hx.eq_of_sub_eq_zero
  have h := Function.surjInv_eq (f := Ideal.Quotient.mk (kerIdeal x hx)) Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk _ r)
  rw [Ideal.Quotient.eq] at h
  exact h

theorem quotientFun_mul (a b : R ⧸ kerIdeal x hx) : quotientFun x hx (a * b) = quotientFun x hx a * quotientFun x hx b := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, quotientFun_mk, quotientFun_mk, quotientFun_mk, hx.mul]

theorem quotientFun_add_le (a b : R ⧸ kerIdeal x hx) :
    quotientFun x hx (a + b) ≤ max (quotientFun x hx a) (quotientFun x hx b) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_add, quotientFun_mk, quotientFun_mk, quotientFun_mk]
  exact hx.add a b

theorem quotientFun_nonneg (a : R ⧸ kerIdeal x hx) : 0 ≤ quotientFun x hx a := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [quotientFun_mk]
  exact hx.nonneg a

theorem quotientFun_eq_zero_iff (a : R ⧸ kerIdeal x hx) : quotientFun x hx a = 0 ↔ a = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [quotientFun_mk, Ideal.Quotient.eq_zero_iff_mem, mem_kerIdeal]

theorem quotientFun_pos {a : R ⧸ kerIdeal x hx} (h : a ≠ 0) : 0 < quotientFun x hx a :=
  lt_of_le_of_ne (quotientFun_nonneg hx a) (Ne.symm ((quotientFun_eq_zero_iff hx a).not.2 h))

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
