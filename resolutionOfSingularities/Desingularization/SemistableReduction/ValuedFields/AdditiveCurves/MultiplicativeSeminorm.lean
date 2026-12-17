import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SpectralNorm
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {R : Type u} [CommRing R]

structure IsMultiplicativeSeminorm (x : R → ℝ) : Prop where
  mul : ∀ a b, x (a * b) = x a * x b
  add : ∀ a b, x (a + b) ≤ max (x a) (x b)
  one : x 1 = 1
  zero : x 0 = 0
  nonneg : ∀ a, 0 ≤ x a
  neg : ∀ a, x (-a) = x a

theorem IsMultiplicativeSeminorm.le_norm_sub {x : R → ℝ} (hx : IsMultiplicativeSeminorm x) (a b : R) : x a ≤ max (x b) (x (a - b)) := by
  have h := hx.add b (a - b)
  rwa [add_sub_cancel] at h

theorem IsMultiplicativeSeminorm.eq_of_sub_mem {x : R → ℝ} (hx : IsMultiplicativeSeminorm x) {a b : R} (h : x (a - b) = 0) : x a = x b := by
  have h1 := hx.le_norm_sub a b
  have h2 := hx.le_norm_sub b a
  rw [← neg_sub, hx.neg, h] at h2
  rw [h] at h1
  exact le_antisymm (h1.trans (max_le le_rfl (hx.nonneg b)))
    (h2.trans (max_le le_rfl (hx.nonneg a)))

def kernelIdeal (x : R → ℝ) (hx : IsMultiplicativeSeminorm x) : Ideal R where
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

theorem mem_kernelIdeal {x : R → ℝ} {hx : IsMultiplicativeSeminorm x} {r : R} : r ∈ kernelIdeal x hx ↔ x r = 0 := Iff.rfl

instance instIsPrimeKernelIdeal (x : R → ℝ) (hx : IsMultiplicativeSeminorm x) : (kernelIdeal x hx).IsPrime where
  ne_top' := by
    intro h
    have h1 : (1 : R) ∈ kernelIdeal x hx := h ▸ Submodule.mem_top
    rw [mem_kernelIdeal, hx.one] at h1
    exact one_ne_zero h1
  mem_or_mem' := by
    intro a b h
    rw [mem_kernelIdeal, hx.mul] at h
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl h
    · exact Or.inr h

variable (x : R → ℝ) (hx : IsMultiplicativeSeminorm x)

noncomputable def residueClass : R ⧸ kernelIdeal x hx → ℝ := fun d => x (Function.surjInv Ideal.Quotient.mk_surjective d)

variable {x}

theorem reduction_mk (r : R) : residueClass x hx (Ideal.Quotient.mk _ r) = x r := by
  unfold residueClass
  apply hx.eq_of_sub_mem
  have h := Function.surjInv_eq (f := Ideal.Quotient.mk (kernelIdeal x hx)) Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk _ r)
  rw [Ideal.Quotient.eq] at h
  exact h

theorem reduction_mul (a b : R ⧸ kernelIdeal x hx) : residueClass x hx (a * b) = residueClass x hx a * residueClass x hx b := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, reduction_mk, reduction_mk, reduction_mk, hx.mul]

theorem reduction_add (a b : R ⧸ kernelIdeal x hx) :
    residueClass x hx (a + b) ≤ max (residueClass x hx a) (residueClass x hx b) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_add, reduction_mk, reduction_mk, reduction_mk]
  exact hx.add a b

theorem reduction_nonneg (a : R ⧸ kernelIdeal x hx) : 0 ≤ residueClass x hx a := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [reduction_mk]
  exact hx.nonneg a

theorem reduction_eq_zero_iff (a : R ⧸ kernelIdeal x hx) : residueClass x hx a = 0 ↔ a = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [reduction_mk, Ideal.Quotient.eq_zero_iff_mem, mem_kernelIdeal]

theorem reduction_pos {a : R ⧸ kernelIdeal x hx} (h : a ≠ 0) : 0 < residueClass x hx a :=
  lt_of_le_of_ne (reduction_nonneg hx a) (Ne.symm ((reduction_eq_zero_iff hx a).not.2 h))

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness
