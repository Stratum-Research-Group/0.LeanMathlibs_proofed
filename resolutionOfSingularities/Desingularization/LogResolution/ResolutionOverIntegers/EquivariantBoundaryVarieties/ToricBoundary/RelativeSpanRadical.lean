import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.UnitMonomial
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem spanIn_spanIn (O : Subalgebra k L) (X : Set L) : spanIn O (spanIn O X) = spanIn O X := by
  unfold spanIn
  rw [Submodule.span_coe_eq_restrictScalars, Submodule.restrictScalars_self]

theorem radicalIn_spanIn (O : Subalgebra k L) (X : Set L) : radicalIn O (spanIn O X) = radicalIn O X := by
  ext f
  simp only [radicalIn, Set.mem_ofPred_eq, spanIn_spanIn]

theorem mul_mem_spanIn {O : Subalgebra k L} {X : Set L} {w t : L} (hw : w ∈ O) (ht : t ∈ X) :
    w * t ∈ spanIn O X := by
  have h : w * t = (⟨w, hw⟩ : O) • t := rfl
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ht)

theorem spanIn_eq_of_unit_multiples {O : Subalgebra k L} {T₁ T₂ : Set L}
    (h₁ : ∀ x ∈ T₁, ∃ w t, IsUnitIn O w ∧ t ∈ T₂ ∧ x = w * t) (h₂ : ∀ x ∈ T₂, ∃ w t, IsUnitIn O w ∧ t ∈ T₁ ∧ x = w * t) :
    spanIn O T₁ = spanIn O T₂ := by
  have key : ∀ {A B : Set L}, (∀ x ∈ A, ∃ w t, IsUnitIn O w ∧ t ∈ B ∧ x = w * t) →
      spanIn O A ⊆ spanIn O B := by
    intro A B h
    unfold spanIn
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    intro x hx
    obtain ⟨w, t, hw, ht, rfl⟩ := h x hx
    exact mul_mem_spanIn hw.1 ht
  exact Set.Subset.antisymm (key h₁) (key h₂)

theorem spanIn_singleton_mul_of_isUnitIn {O : Subalgebra k L} {w t : L} (hw : IsUnitIn O w) : spanIn O {w * t} = spanIn O {t} := by
  refine spanIn_eq_of_unit_multiples ?_ ?_
  · rintro x rfl
    exact ⟨w, t, hw, rfl, rfl⟩
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    refine ⟨w⁻¹, w * t, ⟨hw.2.2, inv_ne_zero hw.2.1, by rw [inv_inv]; exact hw.1⟩, rfl, ?_⟩
    rw [hx, ← mul_assoc, inv_mul_cancel₀ hw.2.1, one_mul]

theorem radicalIn_singleton_mul_of_isUnitIn {O : Subalgebra k L} {w t : L} (hw : IsUnitIn O w) : radicalIn O {w * t} = radicalIn O {t} := by
  ext f
  simp only [radicalIn, Set.mem_ofPred_eq, spanIn_singleton_mul_of_isUnitIn hw]

theorem mem_radicalIn_unitMonomial_of_mem_monoid {O : Subalgebra k L} {πO : Set L} (C : LogCoordinates O πO) {f : L} (hf : f ∈ radicalIn O πO)
    {a : Fin C.r → ℤ} (ha : a ∈ C.Q) : f ∈ radicalIn O {(unitMonomial C.e a : L)} := by
  obtain ⟨a₀, ha₀, hsat, hrad⟩ := C.bdry
  rw [hrad] at hf
  obtain ⟨hfO, m, hm⟩ := hf
  obtain ⟨s, hs⟩ := mem_spanIn_singleton_iff.1 hm
  obtain ⟨n, hn⟩ := hsat a ha
  refine ⟨hfO, m * n, mem_spanIn_singleton_iff.2 ⟨s ^ n * ⟨_, C.mem _ hn⟩, ?_⟩⟩
  have e1 : unitMonomial C.e (n • a₀) = unitMonomial C.e (n • a₀ - a) * unitMonomial C.e a := by
    rw [← unitMonomial_add, sub_add_cancel]
  have e2 : ((unitMonomial C.e (n • a₀) : Lˣ) : L) = ((unitMonomial C.e a₀ : Lˣ) : L) ^ n := by
    rw [unitMonomial_nsmul, Units.val_pow_eq_pow_val]
  have e3 : ((unitMonomial C.e (n • a₀) : Lˣ) : L) =
      ((unitMonomial C.e (n • a₀ - a) : Lˣ) : L) * ((unitMonomial C.e a : Lˣ) : L) := by
    rw [e1, Units.val_mul]
  have e4 : ((s ^ n * ⟨_, C.mem _ hn⟩ : O) : L) = (s : L) ^ n * ((unitMonomial C.e (n • a₀ - a) : Lˣ) : L) := by
    rw [Subalgebra.coe_mul, Subalgebra.coe_pow]
    rfl
  rw [pow_mul, ← hs, mul_pow, e4, mul_assoc, ← e3, e2]
  rfl

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussDescent
